"""Test an independently generated signed SPL handler with actual local VM receipts."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PORT/"tools"),str(PORT/"lean_core")]
from port_debit import lower_debit
import integrated
from integrated import check


def generate(lean, out):
    handler = lean/"Percolator/Core/Impl/ClaimReward.lean"
    helpers = lean/"Percolator/Core/Impl/PotPayout.lean"
    dispatcher = lean/"Percolator/Core/Program.lean"
    records = lean/"Percolator/Records.lean"
    constants = lean/"Percolator/Layout.lean"
    profile = PORT/"lean_core/port-debit-profile.json"
    out.mkdir(parents=True,exist_ok=True)
    target = out/"debit.root"
    subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(handler),
                    "--support",str(helpers),"--dispatcher",str(dispatcher),"--records",str(records),
                    "--constants",str(constants),"--profile",str(profile),"-o",str(target)],check=True)
    src = target.read_text()
    assert 'sign_with(vault, ["dvlt", dex.key, explicit_bump(dex.vault_bump)])' in src
    assert "market.rewards = market.rewards - amount" in src
    assert "if asked == 0\n    amount = market.rewards\nend" in src
    data = dict(handler=handler.read_text(), record_source=records.read_text(), constants=constants.read_text(),
                dispatcher=dispatcher.read_text(),support=helpers.read_text(),profile=json.loads(profile.read_text()))
    for key, before, after in [
        ("handler","if asked == 0","if asked == 1"),
        ("handler","rewardAccrued rest","insurance rest"),
        ("handler","left nothingStays","left insuranceStays"),
        ("handler",".account auth",".account dest"),
        ("handler","← keyIsZero","← keyIsNonzero"),
        ("support","Scalar.sub v.held v.amount","Scalar.add v.held v.amount"),
        ("support","programs := .classic","programs := .other"),
        ("support",".pda vault",".pda auth"),
        ("support","fun v _ => v.amount","fun v _ => v.held"),
        ("support","Scalar.pure ()","Scalar.require false PErr.invalidParams")]:
        changed = data[key].replace(before, after)
        assert changed != data[key],before
        try:
            lower_debit(**{**data,key:changed})
        except ValueError:
            continue
        raise AssertionError(("unsupported debit accepted",before))
    # A different selector, seed and field name change the actual output.
    alt = {**data, "constants":data["constants"].replace("0x746C7664","0x64636261")
           .replace(":= 21\n",":= 51\n")}
    alt["handler"] = data["handler"].replace("rewardAccrued","unclaimed")
    alt["record_source"] = data["record_source"].replace("rewardAccrued","unclaimed")
    alt["profile"] = json.loads(profile.read_text())
    alt["profile"]["fields"]["mkt"].pop("rewardAccrued")
    alt["profile"]["fields"]["mkt"]["unclaimed"] = "earned"
    other = lower_debit(**alt)
    assert '["abcd", dex.key' in other and "require tag == 51" in other and "market.earned" in other
    return src


def main(lean, out, integrated_image, lean_image=None):
    src = generate(lean,out)
    _, options, _ = check.plan()
    # The single-route compiler rejects pair-specific error mappings for
    # accounts that belong exclusively to other dispatch rows.
    roles = {line.split()[1] for line in src.splitlines() if line.startswith(("account ","callee "))}
    options["errors"] = {key:value for key,value in options["errors"].items()
                         if not key.startswith("alias.") or set(key.split(".")[1:]) <= roles}
    assert {k for k in options["errors"] if k.startswith("alias.")} == {"alias.authority.market"}
    options.update(owner_before_size=True,trailing_inputs={src},runtime_cpi_writes={src:("vault","destination")})
    routes = [(21,src)]
    image = check.bundle(routes,**options)
    report = check.check_bundle(routes,image,reads=True,direct_fields=True,**options)
    assert report["elf_sha256"] == sha256(image).hexdigest()
    writes = report["handlers"][0]["direct_fields"]
    assert [(f["account"],f["field"],f["offset"],f["width"]) for f in writes] == [("market","rewards",400,8)], writes
    (out/"debit.elf").write_bytes(image)
    print("Standalone debit",len(image),report["elf_sha256"],flush=True)
    full = integrated_image.read_bytes()
    assert sha256(full).hexdigest()==integrated.ELF_SHA
    peers = [("integrated Rootbit",full)]
    if lean_image is not None:
        peers.append(("Lean Core",check.reference(lean_image)))
    wallets = {k.pubkey():k for k in (check.Keypair() for _ in range(6))}
    payer,dex,pfl,owner,other,market = wallets
    pid = check.Pubkey.new_unique()
    histories = [case for case in check.market_cases(dex,pfl,owner,other,market,pid,check.DEPOSIT,check.SLOT)
                 if case[0].split()[:2]==["payout","21"]]
    assert len(histories)==33 and sum(row[2] is None for row in histories)==9
    for label, peer in peers:
        for name,calls,failure,state in histories:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("CLI debit vs",label,"and independent model: 9 commits, 24 rejections with exact SPL and rollback checks")
    print("Separate ELF only. No linked generation or formal-proof credit.")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
