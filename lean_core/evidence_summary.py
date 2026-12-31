"""Assemble a reviewable manifest for one linked ELF.

Run after the signed comparisons, all listed source checks and the
independent rechecks on this exact file. No count of test cases, machine
scopes or generated modules can authorize a production release here.
"""
from pathlib import Path
from hashlib import sha256
import sys
import json

SCOPES={5:3,14:1,16:1,22:3}
UNRESOLVED={11:"Trade",15:"Takeover",23:"TradeWithMatcher"}


def main(folder):
    def read(path):
        return json.loads((folder/path).read_text())
    assert __debug__
    core=read("cli-build/build.json")
    candidate=read("combined/report.json")
    review=read("review-index.json")
    digest=sha256((folder/"cli-build/partial.elf").read_bytes()).hexdigest()
    assert digest==candidate["elf_sha256"]==review["candidate_sha256"]==core["elf_sha256"]
    assert digest==sha256((folder/"cli-sdk/partial.elf").read_bytes()).hexdigest()
    assert core["compiler"]!=read("cli-sdk/build.json")["compiler"]
    assert not core["complete"] and not core["formal_equivalence"]
    assert core["manual"]==candidate["manual"]==sorted(UNRESOLVED)
    assert core["generated"]==candidate["generated"] and len(core["generated"])==20
    assert (candidate["transactions"],candidate["commits"],candidate["rollbacks"])==(86,82,4)
    assert len(review["rows"])==23
    for key,row in review["rows"].items():
        tag=int(key)
        assert row["generated"]==(tag in core["generated"])==(tag not in UNRESOLVED)
        if row["generated"]:
            row["binding"]=core["bindings"][key]
        else:
            row["manual_body"]=UNRESOLVED[tag]
        row["parity_with_upstream_promises"]="open"
        if tag in SCOPES:
            path=f"cli-certificates/{tag}/cli-scopes.json"
            scopes=read(path)
            assert len(scopes)==SCOPES[tag]
            assert len({s["promise_sha256"] for s in scopes})==len(scopes)
            for s in scopes:
                assert s["status"]=="proved" and s["entry_pc"]==0 and s["selected_input_byte"]==tag
                assert s["elf_sha256"]==digest and s["claims"]==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved")
            row["fixed_abi_scopes"]=dict(path=path,count=len(scopes))
    result=dict(experimental=True,release_ready=False,cli_complete=False,proof_parity=False,
                sha256=digest,compiler=core["compiler"],compatibility=read("cli-sdk/build.json")["compiler"],
                execution="All selectors committed at least once in the signed history. Coverage only.",
                unresolved=UNRESOLVED,selectors=review["rows"],history_obligations=review["shared"],
                extra_market_elf_check="Separate workflow. No certificate included for this selector.")
    (folder/"verification-summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Checked exact CLI artifact, 23 review rows, 20 generated bindings and 8 fixed ABI scopes.")
    print("Three manual entries. Formal parity is open. This is not a release.")


if __name__=="__main__":
    main(Path(sys.argv[1]))
