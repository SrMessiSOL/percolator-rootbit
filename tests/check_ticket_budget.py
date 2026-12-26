"""Check both sides of an independent ticket issuance boundary with fresh local VMs."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from budget_compat import MAXIMUM, Plan, assess, compare_limits
from check_v16_integrated import load_tests


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    load_tests(None)
    import initialization_vm as vm
    from rb.dispatch import bundle
    from rb.project import source

    code = source(HERE / "issue_ticket.root")
    guard = "require ticket.live == 0 else 16"
    assert code.count(guard) == 1
    clear = code.replace(guard, guard + "\nzero_tail(ticket)")
    state = vm.address_data(1)
    state[vm.market] = vm.Account(10**9, vm.number(42, 8), vm.program)
    state[vm.portfolio] = vm.Account(10**9, bytes(81), vm.program)
    issue = vm.instruction(bytes([71]), [vm.market, vm.portfolio])
    seats = b"".join(vm.number(7, 2) + vm.number(i, 2) + bytes(4) + vm.number(42 + i, 8)
                     for i in (1, 2, 3))
    ticket = b"\1" + bytes(vm.owner) + seats

    def simulator(text):
        binary = bundle([(71, text)], decode_first=True)

        def run(limit):
            after, error, wire, fee, inner, units = vm.execute(binary, state, [issue], limit=limit)
            expected = {**state, vm.PAYER: vm.Account(10**10 - fee, b"", vm.system)}
            if error is None:
                expected[vm.market] = vm.Account(10**9, vm.number(45, 8), vm.program)
                expected[vm.portfolio] = vm.Account(10**9, ticket, vm.program)
            assert after == expected and not inner
            return after, error, (inner, wire, fee), units

        return run

    direct, clearing = simulator(code), simulator(clear)
    low, high = direct(MAXIMUM)[3], clearing(MAXIMUM)[3]
    assert (low, high) == (913, 915), (low, high)
    for limit in range(low - 1, high + 2):
        for left, right, first, second in ((direct, clearing, low, high),
                                            (clearing, direct, high, low)):
            a, b = left(limit), right(limit)
            verdict = assess(a, b, limit)
            assert (a[1] is None, b[1] is None) == (limit >= first, limit >= second)
            for threshold, meter in ((first, verdict.reference_meter), (second, verdict.candidate_meter)):
                assert meter == ("ProgramFailedToComplete" if limit < threshold else None)
            assert verdict.strict == (limit < low or limit >= high)
            plan = compare_limits(left, right, limit=limit)
            if limit < low:
                assert plan == Plan("same rejection")
            elif limit < high:
                assert plan == Plan("rebuild", 1007)
            else:
                assert plan == Plan("equal")
    print("Ticket registry checked in both directions at 912..916 CU")


if __name__ == "__main__":
    main()
