"""Generate guarded PDA payouts and compare committed effects with two independent oracles."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PORT/"tools"),str(PORT/"lean_core")]
from port_guarded import lower_guarded
import integrated
from integrated import check


def generate(lean, out):
    out.mkdir(exist_ok=True,parents=True)
    handler = lean/"Percolator/Core/Impl/PotPayout.lean"
    helpers = lean/"Percolator/Core/Impl/Settle.lean"
    dispatcher = lean/"Percolator/Core/Program.lean"
    records = lean/"Percolator/Records.lean"
    constants = lean/"Percolator/Layout.lean"
    result={}
    for tag,entry,rounding,other in [(9,"insurance","bpsFloor all","bpsCeil all"),
                                     (25,"buffer","bpsCeil value","bpsFloor value")]:
        profile = PORT/f"lean_core/port-guarded-{entry}.json"
        target = out/f"{entry}.root"
        subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(handler),
                        "--support",str(helpers),"--dispatcher",str(dispatcher),"--records",str(records),
                        "--constants",str(constants),"--profile",str(profile),"-o",str(target)],check=True)
        src=target.read_text()
        assert f"require tag == {tag} else 30" in src and f"market.{entry} = left" in src
        assert 'sign_with(vault, ["dvlt", dex.key, explicit_bump(dex.vault_bump)])' in src
        data=dict(handler=handler.read_text(),record_source=records.read_text(),
                  constants=constants.read_text(),dispatcher=dispatcher.read_text(),
                  support=helpers.read_text(),profile=json.loads(profile.read_text()))
        assert lower_guarded(**data)==src
        for key,before,after in [
            ("handler","Scalar.sub v.held v.amount","Scalar.add v.held v.amount"),
            ("handler","programs := .classic","programs := .other"),
            ("handler",".pda vault",".pda dest"),
            ("handler","← myKey","← keyIsNobody"),
            ("handler",f".{entry} v]",".rewardAccrued v]"),
            ("support",rounding,"missingHelper x")]:
            changed = data[key].replace(before,after)
            assert changed!=data[key],before
            try:
                lower_guarded(**{**data,key:changed})
            except ValueError:
                continue
            raise AssertionError(("unsupported guarded withdrawal accepted",before))
        # Altering a valid operation in an imported helper changes emitted arithmetic.
        alt = lower_guarded(**{**data,"support":data["support"].replace(rounding,other)})
        assert alt!=src and (" + 9999)" in alt)!=(" + 9999)" in src)
        result[tag]=src
    return result


def histories(wallets,pid):
    payer,dex,pfl,owner,other,market=wallets
    rows = [case for case in check.market_cases(dex,pfl,owner,other,market,pid,check.DEPOSIT,check.SLOT)
            if case[1] and all(c.data and c.data[0] in (9,25) for c in case[1])]
    assert len(rows)==81 and sum(failure is None for _,_,failure,_ in rows)==23
    assert {"insurance exact backing","insurance backing short","saturated insurance basis",
            "unrepresentable open worth","backing failure reverses CPI","payout stored noncanonical bump",
            "buffer exact backing long","buffer exact backing short"}<={name for name,*_ in rows}
    return rows


def main(lean, out, control, lean_image=None):
    parts=generate(lean,out)
    _,options,_=check.plan()
    roles = {line.split()[1] for line in parts[9].splitlines() if line.startswith(("account ","callee "))}
    options["errors"]={k:v for k,v in options["errors"].items()
                       if not k.startswith("alias.") or set(k.split(".")[1:])<=roles}
    assert {k for k in options["errors"] if k.startswith("alias.")}=={"alias.authority.market"}
    options.update(owner_before_size=True,trailing_inputs=set(parts.values()),
                   runtime_cpi_writes={src:("vault","destination") for src in parts.values()})
    routes=sorted(parts.items())
    image=check.bundle(routes,**options)
    report=check.check_bundle(routes,image,reads=True,direct_fields=True,**options)
    assert report["elf_sha256"]==sha256(image).hexdigest()
    writes = {tuple(h["selectors"]):[(f["account"],f["field"],f["offset"],f["width"])
              for f in h["direct_fields"]] for h in report["handlers"]}
    assert writes=={(9,):[("market","insurance",368,8)],(25,):[("market","buffer",392,8)]},writes
    (out/"guarded.elf").write_bytes(image)
    print("Guarded candidate",len(image),report["elf_sha256"],flush=True)
    full=control.read_bytes()
    assert sha256(full).hexdigest()==integrated.ELF_SHA
    peers=[("Rootbit control",full)]
    if lean_image is not None:
        peers.append(("Lean Core",check.reference(lean_image)))
    wallets={k.pubkey():k for k in (check.Keypair() for _ in range(6))}
    payer,_,pfl,*_=wallets
    pid=check.Pubkey.new_unique()
    rows=histories(wallets,pid)
    for label,peer in peers:
        for name,calls,failure,state in rows:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("Generated payouts vs",label,"and independent model: 23 commits, 58 rejections including CPI rollback")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
