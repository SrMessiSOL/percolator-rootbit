"""Rerun existing Core source obligations on the current generated files.

This job keeps the original source models and their assumptions. In particular
the OfferCall projections use the traversal model and declared role checks. These are local results, not proofs of the
complete operation or of its place in a reachable Core history.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from current_core import CURRENT_COMPILER, verify_image, TAGS, UPSTREAM, pin, require


def main(project):
    compiler = Path(os.environ["ROOTBIT_HOME"]).resolve()
    pin(compiler, CURRENT_COMPILER)
    sys.path.insert(0, str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents, "wrong compiler")
    import source_credit, source_lookup, source_claim, source_init, source_price, source_search, source_offer

    meta = json.loads((project/"build.json").read_bytes())
    inv = json.loads((project/"inventory.json").read_bytes())
    require(__debug__ and meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER
            and meta["generated"] == TAGS and meta["complete"] and not meta["manual"]
            and inv["complete"] and not inv["missing"] and meta["source_changes"] == [7, 12, 25],
            "unexpected current project")
    verify_image(meta, (project/"program.elf").read_bytes())
    sources, hashes = {}, {}
    for tag in (0, 4, 6, 7, 8, 11, 13, 15, 17, 23, 24):
        row = inv["selectors"][str(tag)]
        path = (project/row["output"]).resolve()
        require(path.parent == project and row["generated"] and not row["linked_only"], "handler binding")
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == row["source_sha256"] == meta["bindings"][str(tag)]["source"],
                "stale output for " + str(tag))
        sources[tag], hashes[tag] = raw.decode(), row["source_sha256"]
    require(sources[8] == sources[24], "expected a single shared PayIn")
    source_credit.verify(sources[6], (6,), current=True)
    source_credit.verify(sources[8], (8, 24), current=True)
    source_lookup.verify(sources[7], current=True, withdraw_all=True)
    source_claim.verify(sources[17])
    source_search.main(sources[13])
    source_offer.main(project)
    source_init.main(project)
    source_price.main(project)
    scope = {model.__name__:model.__doc__ for model in (source_credit, source_lookup, source_claim,
             source_search, source_offer, source_init, source_price)}
    report = dict(reference=UPSTREAM, compiler=CURRENT_COMPILER, elf_sha256=meta["elf_sha256"],
                  source_sha256=hashes, model_scopes=scope, formal_equivalence=False)
    # Keep every check bound to this project's generated sources. Report
    # independent errors together without downgrading failed proofs.
    import current_create, current_payin, current_resolve, current_exit, current_records
    import current_genesis, current_claims, current_offers
    checks, failures = {}, []
    for module in (current_create, current_payin, current_resolve, current_exit, current_records,
                   current_genesis, current_claims, current_offers):
        try:
            checks[module.__name__] = module.verify(project)
            print("Checked Rootbit source", module.__name__, flush=True)
        except Exception as error:
            failures.append(error)
            error.add_note(module.__name__)
    if failures:
        raise ExceptionGroup("Core source obligations", failures)
    report.update(checks=checks)
    (project/"current-source.json").write_text(json.dumps(report, indent=2)+"\n")
    print("Rechecked existing conditional source models", sorted(sources))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
