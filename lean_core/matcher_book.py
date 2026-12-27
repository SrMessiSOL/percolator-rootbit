"""One owner-bound matcher route sharing the complete direct order-book fill."""

from textwrap import dedent, indent

from matcher import HERE, block


def _current(book, side):
    """Reuse the margin calculation and only the cache check of a zero leg."""
    start = f"    let {side}raw:u64 = {side}long + {side}short\n"
    stop = f"\n    else\n        if {side}raw != 0\n"
    margins, checks = block(book, start, stop).split("    if quantity == 0\n")
    return margins + indent(dedent(checks), "    ") + "\n"


def _exchange(pairs, label):
    # Only the financial calculation sees buyer/seller order. Never exchange
    # the portfolio keys, slot indices, or position occupancy bitmaps.
    code = "    if taker_buys == 0\n"
    for left, right in pairs:
        saved = f"{label}_{left}"
        code += f"        let {saved}:u64 = {left}\n        {left} = {right}\n        {right} = {saved}\n"
    return code + "    end\n"


def _preflight(book):
    # On a zero leg the credit sum is checked before CPI. The same sums
    # are rebuilt below for the actual purse checks after the CPI.
    balances = block(book, "    var pool:u64", "    var count:u64")
    funding = block(book, "    var invalid_funds:", "    if quantity != 0\n        require bunpaid")
    available = block(book, "    if available > gains\n", "    let braw:u64")
    credit = block(book, "    require invalid_funds == 0 else 34\n    if market.status",
                   "    if quantity != 0\n        market.active")
    look_only = _current(book, "b") + balances + funding + available + credit
    return _current(book, "a") + "    if quantity == 0\n" + indent(look_only, "    ")


def _request(book, scan):
    values = ("flags", "market.number", "quantity", "market.mark", "band", "contracts")
    rows = [[f"offer{i}_{j}" for j in range(len(values))] for i in range(8)]
    flat = [name for row in rows for name in row]
    variables = "".join(f"var {name}:u64 = 0\n" for name in flat)
    copy_row = "".join(
        f"        if offered == {i}\n" +
        "".join(f"            {name} = {value}\n" for name, value in zip(row, values, strict=True)) +
        "        end\n" for i, row in enumerate(rows))
    return f"""var offered:u64 = 0
let original_b:u64 = bremaining
let original_a:u64 = aremaining
{variables}{scan}{_preflight(book)}    else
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
        var contracts:u64 = 0
        if along != 0
            flags = flags + 65536
            contracts = u64(u128(along) * u128(market.longs) / u128(market.long_basis))
        end
        if ashort != 0
            flags = flags + 131072
            contracts = u64(u128(ashort) * u128(market.shorts) / u128(market.short_basis))
        end
        let band:u64 = market.im_bps - market.mm_bps
{copy_row}        offered = offered + 1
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
bremaining = original_b
aremaining = original_a
bcredit = 0
acredit = 0
var consumed:u64 = 0
"""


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
    init = block(book, "let most:u64", "for i in 0..len(trade_books)")
    scan = (block(book, "for i in 0..len(trade_books)", "    let buyer_reduce:")
            + """    let only_reduce:u64 = wire8(at)
    let taker_buys:u64 = wire8(at + 1)
    var quantity:u64 = wire64(at + 2)
    var limit_price:u64 = wire64(at + 10)
""" + block(book, "    var stale:u64", "    var pool:u64"))
    accept = """    var buyer_reduce:u64 = 0
    var seller_reduce:u64 = 0
    if quantity != 0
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
    end
"""
    positions = [("b"+field, "a"+field) for field in
                 ("long", "short", "entry", "index", "unpaid", "lock", "debt", "freed")]
    transfers = [("buyer_"+field, "seller_"+field) for field in ("add", "gets", "pays")]
    fill = block(book, "    var pool:u64", "    if available > gains\n")
    settlement = block(book, "    if available > gains\n")
    return (header + init + _request(book, scan) + scan + accept
            + _exchange(positions, "before") + fill
            + _exchange(positions + transfers, "after") + settlement)
