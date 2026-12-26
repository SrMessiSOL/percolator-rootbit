"""Execute one signed transfer against a supplied ELF without loading a reference."""
from check_transfers import (
    Account, LiteSVM, Meta, Instruction, Transaction, FailedTransactionMetadata,
    market, portfolio, user, vault, owner, authority, program, payer, signer,
    system, key, Key, ata, spl, number,
)

keys = [market, portfolio, user, vault]


def resolved(receipt):
    """Resolve CPI keys only across messages, where the compute instruction can shift indices."""
    inner, wire, _ = receipt[2]
    keys = Transaction.from_bytes(wire).message.account_keys
    return receipt[0], [(keys[i.program_id_index], tuple(keys[j] for j in i.accounts),
                         bytes(i.data)) for i in inner]


def run(binary, state, tag, amount, case="", *, limit=None, vm=None, repeat=1):
    vm = LiteSVM() if vm is None else vm
    if case == "stale":
        vm.warp_to_slot(20)
    vm.add_program(program, binary)
    if case == "callee_failure":
        from rb.sbpf import Assembler, elf

        stub = Assembler()
        stub.finish(77)
        vm.add_program(spl, elf(stub.encode_linked()[0]))
    vm.set_account(payer.pubkey(), Account(10**10, b"", system))
    vm.set_account(owner, Account(10**7, b"", system))
    actual = list(keys)
    if case == "wrong_ata":
        actual[-1] = key(81)
    if case == "secondary":
        actual[-1] = Key.find_program_address([bytes(authority), bytes(spl), bytes(key(31))], ata)[
            0
        ]
    for k, a in zip(actual, state):
        vm.set_account(k, a)
    metas = [Meta(owner, case != "unsigned", False)] + [
        Meta(k, False, case != "readonly" + str(i)) for i, k in enumerate(actual)
    ]
    if tag == 4:
        metas.append(Meta(key(82) if case == "wrong_pda" else authority, False, False))
    metas.append(Meta(spl, False, False))
    ix = Instruction(program, bytes([tag]) + number(amount), metas)
    if type(repeat) is not int or repeat < 1:
        raise ValueError("invalid instruction count")
    instructions = [ix] * repeat
    if limit is not None:
        from solders.compute_budget import set_compute_unit_limit
        instructions.insert(0, set_compute_unit_limit(limit))
    tx = Transaction.new_signed_with_payer(
        instructions,
        payer.pubkey(),
        [payer] if case == "unsigned" else [payer, signer],
        vm.latest_blockhash(),
    )
    res = vm.send_transaction(tx)
    failed = isinstance(res, FailedTransactionMetadata)
    meta = res.meta() if failed else res
    inner = [i.instruction() for group in meta.inner_instructions() for i in group]
    accounts = [vm.get_account(k) for k in actual]
    if failed:
        assert accounts == state
    else:
        assert len(inner) == repeat * int(amount != 0)
        for ix in inner:
            assert tx.message.account_keys[ix.program_id_index] == spl
            assert bytes(ix.data) == bytes([3]) + number(amount, 8)
            assert [tx.message.account_keys[i] for i in ix.accounts] == (
                [user, actual[3], owner] if tag == 3 else [actual[3], user, authority]
            )
    assert vm.get_account(payer.pubkey()).lamports == 10**10 - meta.fee()
    assert vm.get_account(owner) == Account(10**7, b"", system)
    return (
        accounts,
        str(res.err()) if failed else None,
        (inner, bytes(tx), meta.fee()),
        meta.compute_units_consumed(),
    )


def mutate(state, i, off, data):
    result = list(state)
    a = result[i]
    result[i] = Account(a.lamports, a.data[:off] + data + a.data[off + len(data) :], a.owner)
    return result
