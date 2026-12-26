"""Pre-clamp conversion checks on the original V16 account layouts."""

import csv
from hashlib import sha256
from pathlib import Path
import sys


MAX = 2**128 - 1


def vectors():
    for margin in (1, 5000, 9999):
        # floor(((floor + 1) * 10000 - 1) / margin) must fit a u128.
        last = ((MAX + 1) * margin) // 10000 - 1
        for floor in (last - 1, last, last + 1):
            yield "floor", floor, margin, 100, 0, 0, floor <= last
    for margin in (0, 10000):
        yield "floor-control", MAX - 1, margin, 100, 0, 0, True
    # ceil((cap + 3) * 10000 / gap) must fit a u128. At a gap of one
    # the fee violates the floor, so use two to exercise the conversion.
    last = MAX * 2 // 10000 - 3
    for cap in (last - 1, last, last + 1, 10**36):
        yield "tail", 10**12, 10000, 9998, 1, cap, cap <= last


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    if len(sys.argv) != 4:
        raise SystemExit("check_width.py ARTIFACTS CANDIDATE EXPECTED_SHA256")
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from edge_replay import ORIGINAL
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from check_v16 import original, run, number, mutate
    from check_v16_extended import history

    candidate = Path(sys.argv[2]).read_bytes()
    digest = sha256(candidate).hexdigest()
    assert digest == sys.argv[3]
    assert sha256(original).hexdigest() == ORIGINAL
    work = Path(sys.argv[1]) / "native-c12/alternate"
    work.mkdir(parents=True, exist_ok=True)
    initial = dict(history(2))["insured"]
    rows = []
    for name, floor, margin, move, fee, cap, fits in vectors():
        state = initial
        for offset, width, value in (
            (502, 16, floor), (518, 16, floor + 1), (550, 8, margin),
            (638, 8, move), (574, 8, fee), (582, 16, cap),
        ):
            state = mutate(state, 0, offset, number(value, width))
        for tag in (3, 4):
            ref = run(original, state, tag, 7)
            trial = run(candidate, state, tag, 7)
            assert ref[2][1:] == trial[2][1:]
            if not fits:
                assert "InvalidAccountData" in ref[1]
            elif name == "tail":
                assert "ProgramFailedToComplete" in ref[1] and ref[3] == 200000
            else:
                assert ref[1] is None
            rows.append((
                name, floor, margin, move, fee, cap, fits, tag, ref[1], trial[1],
                ref[3], trial[3], ref[:3] == trial[:3],
            ))
    assert len(rows) == 30
    with (work / f"width-{digest[:12]}.csv").open("w", newline="") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow((
            "case", "floor", "margin", "move", "fee_bps", "cap", "fits", "tag",
            "ref_error", "candidate_error", "ref_cu", "candidate_cu", "match",
        ))
        writer.writerows(rows)
    print("candidate", digest, "matched", sum(r[-1] for r in rows), "of", len(rows))
    if not all(row[-1] for row in rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
