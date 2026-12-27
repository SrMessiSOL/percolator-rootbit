"""One owner-bound matcher route sharing the complete direct order-book fill."""

from textwrap import dedent, indent

from matcher import HERE, block


def _current(book, side):
    """An absent position has zero raw units, lock and cached margins."""
    start = f"    let {side}raw:u64 = {side}long + {side}short\n"
    stop = f"\n    else\n        if {side}raw != 0\n"
    margins, checks = block(book, start, stop).split("    if quantity == 0\n")
    present = margins.removeprefix(start) + indent(dedent(checks), "    ") + "\n"
    return start + f"    if {side}place < 8\n" + indent(present, "    ") + "    end\n"


def _exchange(pairs, label):
    # Only the financial calculation sees buyer/seller order. Never exchange
    # the portfolio keys, slot indices, or position occupancy bitmaps.
    code = "    if taker_buys == 0\n"
    for left, right in pairs:
        saved = f"{label}_{left}"
        code += f"        let {saved}:u64 = {left}\n        {left} = {right}\n        {right} = {saved}\n"
    return code + "    end\n"


def _credit(book):
    return block(book, "    require invalid_funds == 0 else 34\n    if market.status",
                 "    if quantity != 0\n        market.active")


def _preflight(book):
    # Lean lookCalc retains the credits of look-only markets across CPI.
    balances = block(book, "    var pool:u64", "    var count:u64")
    funding = block(book, "    var invalid_funds:", "    if quantity != 0\n        require bunpaid")
    available = block(book, "    if available > gains\n", "    let braw:u64")
    look_only = _current(book, "b") + balances + funding + available + _credit(book)
    return _current(book, "a") + "    if quantity == 0\n" + indent(look_only, "    ")


def _vacancies():
    # Only context is writable during the call. Before settling any reply,
    # index the original vacancies in ascending order, once per portfolio.
    # A slot takes one nibble and its one-hot mask takes one byte.
    empty_slots = 0x876543210  # pop 0 through 7, then the sentinel 8
    empty_bits = sum(1 << (9 * slot) for slot in range(8))
    return f"""var bvacancies:u64 = {empty_slots}
var avacancies:u64 = {empty_slots}
var bvacant_bits:u64 = {empty_bits}
var avacant_bits:u64 = {empty_bits}
if offered != 0
    if occupied != 0
        bvacancies = 8
        avacancies = 8
        bvacant_bits = 0
        avacant_bits = 0
        var vacant_bit:u64 = 128
        for h in 0..8
            let slot:u64 = 7 - h
            let row:u64 = 136 + slot * 96
            if load8(bid, row) == 0
                bvacancies = bvacancies * 16 + slot
                bvacant_bits = bvacant_bits * 256 + vacant_bit
            end
            if load8(ask, row) == 0
                avacancies = avacancies * 16 + slot
                avacant_bits = avacant_bits * 256 + vacant_bit
            end
            vacant_bit = vacant_bit / 2
        done
    end
end
"""


def _scan(book):
    # Strictly increasing market numbers and the two original counts allow
    # us to stop searching when all live positions have been accounted for.
    declarations = ""
    search = ""
    for side, account, next_var, stop in (
            ("b", "bid", "aplace", "        if load8(ask, base)"),
            ("a", "ask", "bit", "        bit = bit * 2")):
        declarations += f"    var {side}place:u64 = 8\n    var {side}bit:u64 = 0\n"
        declarations += block(book, f"    var {side}long:u64", f"    var {next_var}:u64")
        search += f"        if load8({account}, base) != 0\n"
        search += block(book, f"            if load64({account}, base + 8)", stop)
    loop = (block(book, "    for j in 0..8", "        if load8(bid, base)") + search
            + block(book, "        bit = bit * 2", "    require blong <="))
    return (block(book, "for i in 0..len(trade_books)", "    let buyer_reduce:")
            + block(ORDER, "    let taker_buys:")
            + block(book, "    var stale:u64", "    var bplace:u64")
            + declarations + "    var bit:u64 = 1\n    if bremaining + aremaining != 0\n"
            + indent(loop, "    ") + "    end\n"
            + block(book, "    require blong <=", "    var pool:u64"))


def _remember(s):
    # At most eight nibbles. Codes 0..7 refer to distinct live positions.
    # Code 8 requests a new position. No capacity error until settlement.
    return f"""        {s}slots = {s}slots + stride * {s}place
        {s}changed = {s}changed + {s}bit
"""


def _request(book):
    values = ("flags", "market.number", "quantity", "market.mark", "band", "contracts")
    rows = [[f"offer{i}_{j}" for j in range(len(values))] for i in range(8)]
    flat = [name for row in rows for name in row]
    variables = "".join(f"var {name}:u64 = 0\n" for name in flat)
    copy_row = ""
    for i, row in reversed(list(enumerate(rows))):
        assign = "".join(f"    {name} = {value}\n" for name, value in zip(row, values, strict=True))
        otherwise = "else\n" + indent(copy_row, "    ") if copy_row else ""
        copy_row = f"if offered == {i}\n{assign}{otherwise}end\n"
    return f"""let occupied:u64 = bremaining + aremaining
var offered:u64 = 0
var bslots:u64 = 0
var aslots:u64 = 0
var stride:u64 = 1
{variables}{_scan(book)}{_preflight(book)}    else
        require offered < 8 else 35
        require limit_price != 0 else 50
        var flags:u64 = 0
        if taker_buys != 0
            flags = 1
        end
        if market.status != 0
            flags = flags + 256
        else
            if stale != 0
                flags = flags + 256
            end
        end
        # Offers use floor contracts. The margin code above uses a ceiling.
        var contracts:u64 = araw
        var maker_basis:u64 = market.long_basis
        var maker_oi:u64 = market.longs
        if along != 0
            flags = flags + 65536
        end
        if ashort != 0
            flags = flags + 131072
            maker_basis = market.short_basis
            maker_oi = market.shorts
        end
        if araw != 0
            if maker_basis != maker_oi
                contracts = u64(u128(araw) * u128(maker_oi) / u128(maker_basis))
            end
        end
        let band:u64 = market.im_bps - market.mm_bps
{indent(copy_row, "        ")}{_remember("b")}{_remember("a")}        stride = stride * 16
        offered = offered + 1
    end
done
require bremaining == 0 else 35
require aremaining == 0 else 35
let head:u64 = 2 + offered * 256
let words:u64 = offered * 6
invoke(owner_program(matcher_program, context, ask.matcher), [write(context), read(ask), read(instructions)], [u64(head), u64(nonce), prefix_words(words, {", ".join(flat)})])
require context.lamports != 0 else 32
require context.header == 1413829197 else 32
require context.nonce == nonce else 32
"""


ORDER = """    let only_reduce:u64 = wire8(at)
    let taker_buys:u64 = wire8(at + 1)
    var quantity:u64 = wire64(at + 2)
    var limit_price:u64 = wire64(at + 10)
"""


def _recall(book, s, account):
    # Only context was writable in the CPI. A different market's fill cannot
    # change this slot. Read the live financial fields, leaving new slots zero.
    return block(book, f"    var {s}long:u64", f"    var {s}mm:u64") + f"""    var {s}place:u64 = {s}slots % 16
    {s}slots = {s}slots / 16
    if {s}place < 8
        let {s}base:u64 = 136 + {s}place * 96
        let {s}side:u64 = load8({account}, {s}base + 1)
        let {s}units:u64 = load64({account}, {s}base + 48)
        {s}entry = load64({account}, {s}base + 56)
        {s}unpaid = load64({account}, {s}base + 64)
        {s}lock = load64({account}, {s}base + 88)
        if {s}side == 1
            {s}long = {s}units
            {s}index = market.long_index
        else
            if {s}side == 2
                {s}short = {s}units
                {s}index = market.short_index
            end
        end
    else
        {s}place = {s}vacancies % 16
        if {s}place < 8
            {s}changed = {s}changed + {s}vacant_bits % 256
            {s}vacancies = {s}vacancies / 16
            {s}vacant_bits = {s}vacant_bits / 256
        end
    end
"""


def _fill(book):
    # Every accepted quote has positive price and quantity. Use only the
    # active arms of the direct fill, preserving its checked arithmetic.
    return (block(book, "    var pool:u64", "    if quantity != 0\n        require market.mark")
            + indent(dedent(block(book, "        held_short = bshort", "        if price == 0")), "    ")
            + indent(dedent(block(book, "        gap = 0", "    end\n    # A look-only order")), "    ")
            + block(book, "    var invalid_funds:", "    if quantity != 0\n        require bunpaid")
            + indent(dedent(block(book, "        require bunpaid <=", "    end\n    if available > gains\n")), "    "))


def _settle_position(book, s, stop):
    # Slot reservation and the changed mask are complete. Keep the capacity
    # check exactly where it would occur in direct trading, after quote checks.
    return (block(book, f"    let {s}raw:u64", f"    if quantity == 0\n        if {s}raw != 0")
            + indent(dedent(block(book, f"        if {s}raw != 0\n            require count",
                                  f"        if {s}place == 8")), "    ")
            + f"    require {s}place < 8 else 35\n"
            + indent(dedent(block(book, f"        let {s}offset:u64", stop)), "    "))


def _answers(book):
    accept = """    var buyer_reduce:u64 = 0
    var seller_reduce:u64 = 0
    require consumed < offered else 32
    let answer:u64 = 16 + consumed * 16
    let quoted:u64 = load64(context, answer)
    let filled:u64 = load64(context, answer + 8)
    require market.mark != 0 else 32
    require market.status <= 1 else 32
    require filled > 0 else 32
    require filled <= quantity else 32
    require quoted > 0 else 32
    require quoted <= 1000000000000 else 32
    if taker_buys != 0
        require quoted <= limit_price else 35
        buyer_reduce = only_reduce
    else
        require quoted >= limit_price else 35
        seller_reduce = only_reduce
    end
    quantity = filled
    limit_price = quoted
    consumed = consumed + 1
"""
    positions = [("b"+field, "a"+field) for field in
                 ("long", "short", "entry", "index", "unpaid", "lock", "debt", "freed")]
    transfers = [("buyer_"+field, "seller_"+field) for field in ("add", "gets", "pays")]
    per_answer = (_recall(book, "b", "bid") + _recall(book, "a", "ask") + accept
                  + _exchange(positions, "before") + _fill(book)
                  + _exchange(positions + transfers, "after")
                  + block(book, "    if available > gains\n", "    let braw:u64")
                  + _settle_position(book, "b", "    end\n    let araw:u64")
                  + _settle_position(book, "a", "    end\n    require invalid_funds == 0 else 34\n    if market.status")
                  + _credit(book) + "    market.active = count\n")
    return ("var consumed:u64 = 0\nfor i in 0..len(trade_books)\n    let at:u64 = 1 + i * 18\n"
            + ORDER + "    if quantity != 0\n" + indent(per_answer, "    ") + "    end\ndone\n"
            + block(book, "# Settle the two purses"))


def source():
    """Bind the selector 23 ABI to the selector 11 source before compilation."""
    book = (HERE / "trade_book.root").read_text(encoding="utf-8")
    declarations = {line.split()[1]: line for line in book.splitlines() if line.startswith("account ")}
    header = f"""program matcher_book
checked integers
input tag:u8
{declarations["dex"]}
{declarations["bid"]}
{declarations["buyer"]}
{declarations["ask"]}
account matcher_program
account context mut prefix header:u64 nonce:u64 answers:opaque128
account instructions pinned "Sysvar1nstructions1111111111111111111111111"
{declarations["trade_books"]}
require wire_len() >= 1 + len(trade_books) * 18 else 50
require tag == 23 else 50
{block(book, "require dex.marker", "require ask.holder")}require ask.holder != buyer.key else 35
require is_zero(ask, 72, 32) == 0 else 35
require ask.matcher == context.key else 35
require context.owner == matcher_program.key else 51
require context.lamports != 0 else 32
var nonce:u64 = 0
if context.nonce != 18446744073709551615
    nonce = context.nonce + 1
end
"""
    inventory = block(book, "let most:u64", "for i in 0..len(trade_books)")
    return header + inventory + _request(book) + _vacancies() + _answers(book)
