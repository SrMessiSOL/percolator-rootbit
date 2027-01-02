"""Induction for the lifecycle model of Never.AMarketDoesNotEndInAMoment.

Fix a DEX and market address. The starting record is active and the target
is its market number. The model permits any number of intervening calls,
advances of the clock, failed calls, closures and reuse of that address.
The financial preconditions for successful lifecycle changes are relaxed.

To lift this to the executable one must establish a simulation:
* Initial states satisfy the record and DEX counter bounds below.
* Each successful creation (2), liquidation (12), explicit wind-down (14),
  resolution (16) and close (26) refines its edge, including the date and
  serial effects. An allocation at another address may advance the counter.
* Every other call, including all external effects, preserves these fields
  or decomposes into the permitted edges. A rejection rolls them back.
* The slot read by a handler is the current chain slot and never decreases.
* A linked execution realizes those source effects under its loader ABI.
These obligations are assumptions here. The proof is over the abstract
transition system, independent of the number of replayed transactions.
"""
from dataclasses import dataclass, replace
from pathlib import Path
import sys

import z3 as z

sys.path.insert(0, str(Path(__file__).resolve().parent))
from backing_invariants import MAX, mutation, prove, require, words

ABSENT, ACTIVE, WINDING, RESOLVED = -1, 0, 1, 2


@dataclass(frozen=True)
class State:
    slot: object
    serial: object  # DEX nextMarketId
    number: object
    phase: object
    since: object   # Market.windDownSlot


def valid(s):
    return z.And(words(s.slot, s.serial, s.number, s.since),
                 ABSENT <= s.phase, s.phase <= RESOLVED, s.serial > 0,
                 z.Implies(s.phase != ABSENT, z.And(s.number > 0, s.number < s.serial)),
                 z.Implies(s.phase == ACTIVE, s.since == 0))


def transitions(s, later):
    """Each tuple supplies the edge name, enabling guard and entire successor."""
    yield "time, rollback or unmodified projection", z.And(s.slot <= later, later <= MAX), replace(s, slot=later)
    yield "allocation elsewhere", s.serial < MAX, replace(s, serial=s.serial + 1)
    yield "reuse after close", z.And(s.phase == ABSENT, s.serial < MAX), State(
        s.slot, s.serial + 1, s.serial, ACTIVE, 0)
    yield "stale price", s.phase == ACTIVE, replace(s, phase=WINDING, since=s.slot)
    yield "liquidation", z.Or(s.phase == ACTIVE, s.phase == WINDING), replace(
        s, phase=WINDING, since=z.If(s.phase == ACTIVE, s.slot, s.since))
    yield "resolution", z.And(s.phase == WINDING, s.since < s.slot), replace(s, phase=RESOLVED)
    yield "close", s.phase == RESOLVED, replace(s, phase=ABSENT, number=0, since=0)


def induct(initial, invariant, edges, conclusion):
    """All edges are universally quantified. Prove also rejects vacuous premises."""
    origin, current = initial
    prove("history base", origin, invariant(current))
    for name, guard, successor in edges:
        prove("history step: " + name, z.And(invariant(current), guard), invariant(successor))
    premise, goal = conclusion
    prove("history consequence", z.And(invariant(current), premise), goal)


def main():
    s = State(*z.Ints("slot serial number phase since"))
    first, target, later = z.Ints("first target later")
    origin = z.And(valid(s), s.phase == ACTIVE, s.number == target, s.slot == first)

    def invariant(t):
        same = t.number == target
        return z.And(valid(t), words(first, target), target > 0, t.serial > target,
                     t.slot >= first, z.Implies(t.phase != ABSENT, t.number >= target),
                     z.Implies(z.And(same, t.phase == WINDING), z.And(first <= t.since, t.since <= t.slot)),
                     z.Implies(z.And(same, t.phase == RESOLVED), z.And(first <= t.since, t.since < t.slot)))

    conclusion = z.And(s.number == target, s.phase == RESOLVED), s.slot > first
    induct((origin, s), invariant, transitions(s, later), conclusion)

    # Construct a reachable witness through the same transition relation.
    def step(old, name):
        (guard, new), = [(g, t) for n, g, t in transitions(old, later) if n == name]
        return guard, new

    for path in ("stale price", "liquidation"):
        start_guard, down = step(s, path)
        advance, ticked = step(down, "time, rollback or unmodified projection")
        resolve_guard, end = step(ticked, "resolution")
        closed, gone = step(end, "close")
        reused, fresh = step(gone, "reuse after close")
        witness = z.SolverFor("QF_LIA")
        witness.set(timeout=10000)
        witness.add(origin, start_guard, advance, later == first + 1, resolve_guard,
                    end.phase == RESOLVED, end.number == target, closed, reused,
                    fresh.phase == ACTIVE, fresh.number > target)
        require(witness.check() == z.sat, "no complete lifecycle for " + path)
        print("WITNESS active, wind-down, one tick, resolution, close, reuse via", path)
        # Each mutant admits an actual zero-tick path, with an active start.
        prefix = z.And(origin, start_guard, first > 0, down.number == target)
        mutation(path + " allows resolution at equality", prefix, down.slot > first,
                 z.And(down.phase == WINDING, down.since <= down.slot))
        bad_stamp = replace(down, since=s.since)
        premature, _ = step(bad_stamp, "resolution")
        mutation(path + " omits the new wind-down timestamp", prefix, bad_stamp.slot > first, premature)


if __name__ == "__main__":
    main()
