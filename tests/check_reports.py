"""Check reproduction of recorded reports, including the recorded differences."""

import argparse
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
import sys


MANIFEST = Path(__file__).resolve().parents[1] / "reports" / "INTEGRATION.csv"
FIELDS = ("rows", "matched", "matched_successes", "success_reference_cu",
          "success_candidate_cu", "sha256_lf")

# Match flag, upstream status field, success value, upstream and candidate CU.
# v16-pairs.csv is emitted only after the original lane passes every comparison.
SCHEMAS = {
    "v16-pairs.csv": (None, "status", "ok", "original", "candidate"),
    "v16-order.csv": ("matched", "original_status", "", "original_cu", "candidate_cu"),
    "v16-extra/extended.csv": ("matched", "control_status", "accepted", "control_cu", "candidate_cu"),
    "v16-limits.csv": ("matched", "control", "", "control_cu", "candidate_cu"),
    "contract.csv": ("exact", "original", "", "ref_cu", "rb_cu"),
}
DEFAULT = ("matched", "original", "", "original_cu", "candidate_cu")


def summarize(name, raw):
    data = raw.replace(b"\r\n", b"\n")
    reader = csv.DictReader(StringIO(data.decode("utf-8"), newline=""), strict=True)
    flag, status, accepted, ref, candidate = SCHEMAS.get(name, DEFAULT)
    rows = matched = successes = original_cu = candidate_cu = 0
    for row in reader:
        rows += 1
        if flag is not None:
            if row[flag] == "False":
                continue
            if row[flag] != "True":
                raise ValueError(f"invalid match flag at line {reader.line_num}")
        matched += 1
        if row[status] == accepted:
            successes += 1
            original_cu += int(row[ref])
            candidate_cu += int(row[candidate])
    values = (rows, matched, successes, original_cu, candidate_cu, sha256(data).hexdigest())
    return dict(zip(FIELDS, map(str, values)))


def verify(directory, *, rust_transfers=False, joined=False):
    if not directory.is_dir():
        raise ValueError(f"missing report directory {directory}")
    manifest = MANIFEST.with_name("RUST_TRANSFERS.csv") if rust_transfers else MANIFEST
    if joined:
        manifest = MANIFEST.with_name("JOINED.csv")
    with manifest.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, strict=True)
        if reader.fieldnames != ["report", *FIELDS]:
            raise ValueError("unexpected integration manifest header")
        records = list(reader)
    expected = {r["report"]: r for r in records}
    if not expected or len(records) != len(expected):
        raise ValueError("empty manifest or duplicate report name")
    found = {p.relative_to(directory).as_posix(): p for p in directory.rglob("*.csv")}
    errors = []
    for name in sorted(expected.keys() - found.keys()):
        errors.append(f"missing {name}")
    for name in sorted(found.keys() - expected.keys()):
        errors.append(f"unexpected {name}")
    for name in sorted(expected.keys() & found.keys()):
        try:
            actual = summarize(name, found[name].read_bytes())
            for key in FIELDS:
                if actual[key] != expected[name][key]:
                    errors.append(f"{name} {key} expected {expected[name][key]}, got {actual[key]}")
        except (OSError, ValueError, KeyError, TypeError, csv.Error) as error:
            errors.append(f"{name} could not be read ({error})")
    if errors:
        raise ValueError("\n".join(errors))
    rows = sum(int(r["rows"]) for r in records)
    matches = sum(int(r["matched"]) for r in records)
    print(f"Reproduced {len(records)} reports and LF SHA256 digests with {matches}/{rows} matching rows.")
    print(f"Reproduced {rows - matches} recorded differences. This check does not establish parity.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing all generated integration CSVs")
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--rust-transfers", action="store_true", help="check the Rust transfer profile")
    profiles.add_argument("--joined", action="store_true", help="check the combined opening experiment")
    args = parser.parse_args()
    try:
        verify(args.directory, rust_transfers=args.rust_transfers, joined=args.joined)
    except (OSError, ValueError, csv.Error) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
