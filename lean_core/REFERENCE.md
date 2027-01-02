# Core at be20f92

The target is the set of promises made by [Core's Lean audit](https://github.com/aeyakovenko/percolator-lean/blob/be20f92b596b5ed8779714cc9aa4f4eb62838234/AUDIT.md).
This is a partial verification of an experimental port. Keep it off production networks.

## Reproduction

[Current Core formal parity](../.github/workflows/core-parity.yml) checks the exact inputs
below. It records the original files and compatibility names used when reading them.
The Port CLI rebuilds every handler. It rejects missing routes, manual bodies,
record layout or dispatcher changes, and any source difference from the abe5eed
port outside operations 7, 12 and 25. Earlier references provide frontend profiles
and regression controls. The reference for current behavior is always be20f92.

| Input | Identity |
|---|---|
| [Core program, audit and examples](https://github.com/aeyakovenko/percolator-lean/tree/be20f92b596b5ed8779714cc9aa4f4eb62838234) | `be20f92b596b5ed8779714cc9aa4f4eb62838234` |
| [Unified Rootbit compiler](https://github.com/SrMessiSOL/rootbit/tree/9522e0781ffeea7a57062e217287f684d74baaf6) | `9522e0781ffeea7a57062e217287f684d74baaf6` |
| Lean 4.36.0, lean-svm | `7f545795dafe1424c436162726da5c09634775c0` |
| Lean Core from the upstream manifest, SHA-256 | `1c5840cd5428aad17eadea6dc330c897bf655125bdcfa628acbbe32855333eca` |
| Rootbit Core, SHA-256 | `2c58ea740002116d91e34e57f17c52fb7e25d2eaeaa775974c60fc9397b6a6dc` |

The default policy must also reproduce `07b91d6304a0eb95c2764bdcc126e78deafcdccbee8820cba9b27338e28fce7e` on the identical sources. Both compiler cases run in Actions. Historical projects retain their own compiler pins.

## Rootbit contracts and the generated handlers

[PayIn](payin.root), [PotPayout](pot_payout.root) and [AlwaysCanClose](always_can_close.root)
are Rootbit specifications over the fields observed by the audit. They are kept out
of the deployed instruction table. The unified compiler's verifier checks
their `ensures` clauses and explicit `prove safe` arithmetic checks. The
specifications use the contract syntax of the pinned compiler. The generated
handlers keep their original `checked integers` mode. [The second check](rootbit_observations.py)
links the input and output fields to the symbolic execution of the generated
operations. It requires an accepting contract path with matching results for
every modeled input in scope. Each proof requires a satisfiable domain.

* [Deposits](current_payin.py) use the actual goal selected by 6, 8 or 24,
  the transfer instruction, the payer and the committed token balances.
  This models the declared account checks and relies on the runtime for
  deferred write permissions, transaction setup and classic SPL semantics.
* [Pot withdrawals](current_payout.py) bind 9, 21 and 25 to the debit and
  funded SPL payment. Only 21 permits a zero request to select the full pot.
* [Owner exit](current_exit.py) substitutes the portfolio after 7 into 19,
  including all eight active flags. The free balance is arbitrary at execution.
  The local proof takes the empty position list, SumsExact, valid
  records, funding, distinct account roles and token readiness from the
  original assumptions and reachable-state facts. The refund uses the close
  primitive's semantics. The proof does not establish reachability itself.
* [Distinct portfolio sums](current_sane.py) check the empty and
  inductive cases of the heldIn decomposition. The raw and leg checks
  also cover arbitrary subsets. For unpaid gains the proof follows
  refresh and liquidation, the two successive clipped bookings, side
  selection and joint payment for each fill, clear and claim. Singleton
  bounds and the two close guards exclude orphaned nonempty positions.
  This uses incoming Sane, distinct roles, stable identities, conversion
  and frame premises. The fold concerns the holdings clauses only.
* [Trade witnesses](current_offer_witness.py) execute the generated
  11, 15 and 23 bodies from loaded inputs. Independent Rootbit contracts
  check admission and selected effects for two-market closes and openings,
  stale reductions and whole takeovers. The witnesses vary balances, locks,
  limits and matcher answers on specified books. They assume the stated
  loader, setup and CPI model and do not quantify over all books.
* [Slot identity](current_slots.py) uses all eight rows and checks both
  first-hit and free placement. Each other row remains distinct under
  the incoming identity and storage assumptions. [Lending](current_lending.py)
  checks that loans and realized pool funds do not coexist after each
  collection and payment, including the liquidation joins. A zero limit
  cannot start an advance.
* [OneOfThemWorks](current_walk_witness.py) derives guard obligations
  for 10 when no position is broke and 12 when some are broke and
  their prices permit closure. It uses the singleton Sane projection,
  VaultCovers, ordered markets, strict vault bound, exact arithmetic
  cuts, and the two pass rules. These sufficient conditions do not
  constrain other successes. [Closing interest](close_interest.root)
  follows both sides in active and winding markets. The [buffer
  request](empty_buffer.root) vanishes under exact zero counts and
  the market limits.
* [Price and keeper obligations](current_headline_price.py) cover the
  margin rule, time windows, index changes, funding and the arithmetic
  of shortfalls on a keeper's prefix. They require the documented
  market, coverage, price, lock and continuity hypotheses. The windows
  check arithmetic boundaries, not execution of an entire price history.
* [Timely settlement](current_settled_price.py) bounds index losses on
  both sides and checks their rounding on 10 and 12 under the upstream
  update budget and the indicated transition premises.
* [Account effects](current_frames.py) checks the account write sets of
  0, 6 through 10, 12, 15, 21, 24 and 25 against typed Rootbit effects
  and the modeled Token and System operations. The low bits of the
  takeover counter must indicate exactly one nonzero request. A fresh
  vault has itself as token authority and no delegate. The empty coverage
  argument assumes no earlier market or portfolio of this DEX.
* [Successive takeovers](current_pieces.py) feed the results of one
  generated call to the next for cut long, cut short and uncut long
  cases. They check both fee caps, partial progress, too-small requests,
  and the units of an arbitrary uninvolved holder on those markets.
* [Gain progress](current_gains_progress.py) checks the refresh fixed
  point, local protections on 10, 12 and 15 and the payment arithmetic
  for repeated passes. [Thin positions](current_thin.py) checks when
  to use 12 alone, 10 alone or 10 followed by 12, and the covered-lock
  conditions that exclude the corresponding closure and takeover.
  These use the specified balance and entry assumptions. They do not
  derive every reachable state or construct the unsigned chain.
* [Credit and retained locks](current_credit_witness.py) checks a
  three-market trade with a symbolic division of unpaid gains and
  proportional lock floors on the successive takeover cases above.
  The latter cases have no newly booked loss.
* [Loan repayment](current_lent_return.py) checks the arithmetic of
  the balance invariant under index updates and settlements. The return
  of the advance uses the stated complete support, rounding and loss
  hypotheses. [Uninvolved accounts](current_isolation.py) checks walks
  with no matching keys, owner and matcher requirements, authorized
  pot payments and fills on two previously absent rows, alongside
  the existing frame and money reports.
* [Keeper order](current_orders.py) follows the two upstream refresh
  sequences on decoded records. It compares their final accounts and
  checks the deferred first payment. The general arithmetic argument
  assumes the participant sets, RoomForGains, refresh semantics, stable
  account frame and both paid endpoints.
* [Examples](current_examples.py) asks the solver for successful
  account, market and position records on the actual generated source,
  including three distinct clear outcomes and a positive claim. The
  price reversal passes the seven stored fields to the second update.
  The assignments in `current-examples.json` are model witnesses,
  conditional on the decoded setup, Sane and external effects.
* [Dispatch and field bounds](current_inside.py) binds the selector set and image digest to the generated table. It checks input and account data fields on the 24 typed operations after the loader checks. This projection of ChecksInside excludes dynamic walks, calls and matcher returns.
* [Transfer witnesses](current_transfer_examples.py), [portfolio witnesses](current_portfolio_examples.py) and [trade witnesses](current_trade_examples.py) connect the named examples to generated operations. These include paired refusals, the two portfolio passes, one-way credit, three distinct fills away from the mark and a three-market takeover. Witnesses establish the particular cases only.
* The [inventory](core_promises.py) records the conjuncts of the eight operation bundles and NoRug from the pinned Lean definitions. A component link identifies related work only. It gives no extra proof credit to a bundle or to its components.
* [Inactive and flat rows](current_flat.py) checks the three zero fields of SumsExact at each kind of position write, using the incoming side and basis invariant, decoded disjoint records and the declared frame assumptions. [Group exit](current_leavers.py) derives the three zero balances for NoOpenPosition from the same eight rows as the withdrawal, including an occupied flat position with a gain. [Owner exit](current_exit.py) uses the stronger empty list of positions and also checks all eight withdrawal guards.
* [Exit phases](current_exit_route.py) follow the order of the upstream DEX exit. Wind down, settle each holder once, clear the surviving rows, resolve, claim by physical slot, then sign ALL on the resulting balance. NoGainCut supplies per-market headroom for the payment guarantee. The exit remains available when a gain clips. The suffix and call-count arguments allow arbitrary holder lists and shared destinations, under the stated decoded visit and reachability premises.
* [OneOfThemWorks](current_walk_total.py) threads the same eight positions through both passes, including physical placement, debt saturation, close count and header sums. The sufficient conditions rely on the documented projections of Sane, vault coverage, ordered lookups and wide arithmetic.
* [Market limits](current_market_limits.py) checks the preservation of open interest, raw units, notional, share and zero-price conditions at generated market writes. Other limits such as funding and lending have their own checks.
* [Matcher protocol](current_answers.py) checks the request, single invocation, answer and limit fields of operation 23 for the selected orders and returned context. It uses decoded successful calls, Sane and the declared CPI semantics. It does not require all good answers to make settlement succeed.
* [NoRug](current_no_rug.py) reads the accepting paths from the native lock, buffer, payment, trade and withdrawal contracts. It carries the remaining protected balance across arbitrarily many record steps, with natural-number charges, and checks the initial margin using all eight slots. It relies on the indicated per-visit invariants, frames and source semantics. The full chain-level induction remains open.
* [Sufficient balance and margin conditions](current_affords.py) follow Affords through the final two-party cash and margin guards on 11 and 23, including both reductions at the mark and credited openings. The takeover check on 15 follows TakerIsReady through the fee, lock and margin guards on a new taker row. These are quantified checks after the indicated fill and conversion steps, without assuming the final guard results.
* [Taker margin](current_affords.py) also checks the necessary condition on the replacement row plus the other seven rows, including a nonempty prior position. The first scan skips the hit for the taker's credit. The second scan includes it once, using the updated credit fields. The check assumes the documented funds, share division, settlement and record projections.
* [Premium owed](current_premium.py) uses the clipped difference between the old and new timestamps to extend the incoming funding allowance by at most the configured cap times the newly counted slots. It checks the exact debt bound, the retained timestamp and a reset on empty markets for 11 and 23. The product and division semantics are the cuts of the premium calculation.
* [Record lamports](current_live.py) checks the final clause of Sane on a watched DEX, market or portfolio through construction, normal calls, closes, receipt of rent and cleanup. It assumes the declared runtime and external call frames.
* [Cached margins](current_market_limits.py) checks both positions at the actual maintenance and initial margin writes after 11, 15 and 23. It uses the incoming heldIn bounds, the residual calculation for the two participants, the post-fill market limits and the specified wide arithmetic. The close and addition split checks the prerequisites of [the count step](current_count_trade.py).
* [Trading and reducing at the mark](current_trade_path.py) uses both portfolios, the full losses applied to the pool before payment, the resulting credit, the costs and both closing checks. It uses the stated traversal and arithmetic cuts.
* [Takeovers](current_takeover_path.py) checks the selected piece, flags, carry and settlement branches in both directions. The interpretation of the piece and sufficiency conditions, account traversal and arithmetic cuts remain assumptions.
* [Answered trades](current_answered.py) checks the matcher request and reply against the selected order, including the default and scoped compiler behavior. The policy is limited to the unique 23 route and the named program and context. Pre-call binding, data lengths and returned contents are still checked. The matcher is subject to the upstream answer premise.
* [Sane](current_reached.py) checks position shapes at the source writes, shared choices for the four heldIn sums, distinct subsets for vault coverage and record survival. It uses the stated frame, arithmetic and external effects. Operation 13 uses sanity across DEXes. Vault protection uses OnlyItSigns.
* [Exit](current_exit_path.py) links a survivor or a cleared row to the next action at the same market and slot. The withdrawal argument uses the resolved amount, including the full-balance request.
* [NoRug](current_booked.py) binds the booked amount to the position and carries the unbounded natural tally for the lock and backing clauses across record steps.
* [Places through finish](current_route.py) checks the first available slot, both reservations, the positive order rank and the matcher response cursor on the two ordered passes. On a takeover only the taker needs an empty slot.
* [Exit payout induction](current_exit_paid.py) reads the native booking, resolution, claim and leave relations. It carries the same market denominator, the holder's accumulated lower bound after losses and the recipient's paidTo sum, including repeated destinations.
* [Bounded transitions](current_native.py) run all three trade and takeover
  sources through the typed verifier. Their IR digests must match the linked
  handlers. [State checks](current_offer_state.py) follow the same operands,
  carries and byte arrays through both visits and the final header writes.
  [Cursor and byte proofs](current_offer_bounds.py) use the ordered positive
  requests in both visits. [Checked arithmetic](current_arithmetic.py) uses
  unsigned interval bounds and SMT implications on the dominating conditions.
  The report in `bounded.json` separates account setup, explicit predicates,
  memory, arithmetic and owner-call conditions. Each predicate in the
  [control certificate](offer_call_execution.py) must occur in that execution.
  [Witness families](current_bounded_cases.py) substitute entry states directly
  in the transition and compare both resulting tables and the market fields.
  Quantification over balances or replies in an example leaves its position
  and order shapes fixed. General sufficient conditions still depend on the
  economic projections at scalar cuts.
* [History constructors](current_sane_history.py) check the local and external
  cases of Sane and the three NoRug tallies under the stated entry relations.
  [Exit witnesses](current_exit_history.py) construct decoded instructions and
  prove the prefix steps over arbitrary lists with repeated recipients.
  [Row composition](current_sane_link.py) checks the eight position writers,
  including unique visits and attributed margins. [Exit composition](current_exit_link.py)
  connects the loss walk to remaining locks and common payout destinations.
  These checks use the accounting, lookup and primitive premises in each report.
  An arbitrary list prefix represents an induction step over decoded records.
  Transport from every reachable Core history still needs the entry relation
  for all those projections on one state. No proof credit follows from a link
  in the audit inventory, the traces alone or the signed replay.
* [Portfolio header totals](current_headers.py) classify every writer of
  the three margin totals and the eight rows. [One column](header_column.root)
  is accumulated in physical order, including the takeover participants.
  The zero margins of an incoming flat row are a premise on claims.
  This checks the sum equalities in `SumsExact`, one component of `Sane`.
* [Unsigned exit steps](current_release.py) check the wind-down clock, the
  choice of debt guard, [clearing a settled row](exit_clear.root), [the
  fixed ratio at resolution](exit_release.root) and [claims in any order](exit_collect.root).
  The arithmetic covers the loss and call bounds. These are conditional
  on reachable-state facts, ordered visits and the source model. They
  do not construct the complete unsigned chain of calls from every
  reachable market.
* [Group withdrawal](current_leavers.py) checks the positive members of
  `asking` with the [ALL contract](leave_batch.root). The prefix induction
  carries the vault and each recipient's remaining capacity. Recipients can
  recur. An occupied flat leg is preserved. A zero balance skips the call
  and leaves the bankruptcy flag alone.
* [Maintenance locks](current_lock.py) use [the floor of the surviving
  lock](lock_floor.root) at each booking. The proof connects walk settlement,
  both trade sides and the takeover recipient to the same step, then uses
  induction with the accumulated losses. The margin and booked index
  calculations use the same rounded result words. [Price risk](price_risk.root)
  follows the deficit after booking through the second visit and the
  final buffer write on 12. For 16 and 17 a keyed buffer stays intact.
  Withdrawal on 25 requires the designated key.
* [Backing of gains](current_backed.py) uses the [payment contract](gain_funds.root)
  on the common lending sections of 10, 11, 12, 15 and 23. It checks
  the coverage of other portfolios on a partial payment and checks
  the protected withdrawal on 9. The induction over an arbitrary subset
  uses exact outstanding gains and the stated continuous market premises.
  The check connects the stored unpaid gain to the settled index, and
  treats payments to the chosen subset separately from payments to others.
* [Bankruptcy buffer](current_tallied.py) classifies the writers of bytes
  392 through 399. The [step contract](buffer_floor.root) uses the actual
  active leg count and the drop of the balance. The induction allows
  arbitrary natural floors and cumulative payments. It assumes the stated
  walk, settlement, isolation and continuity premises for a live market.
* [Market creation](current_create.py) and [resolution](current_resolve.py)
  check the emitted Rootbit guards and data writes under the declared loader
  model, including examples from the corresponding audit pages.
  Their [market number](market_number.root) and [payout ratio](resolve_ratio.root)
  contracts observe the counter, slot, status and settlement fields.
* [Record operations](current_records.py) check the admission conditions
  and data effects of opening a portfolio, starting wind-down and setting
  a matcher. The corresponding contracts cover [the signing owner and
  initial balances](open_portfolio.root), [expiry and slot](wind_down.root)
  and [the selected key](matcher_choice.root). The source checks also
  distinguish the three close policies on 19, 26 and 27 and bind the
  [owner refund](close_rent.root), [market rent](close_market_rent.root) or
  [bankruptcy bounty](close_emptied_rent.root) to the designated recipient.
  On all six operations the contract and the source must agree in both
  directions about acceptance on typed inputs. This includes rejected
  calls. The signature policy follows the original account declarations.
  They assume typed calls, disjoint account slices, loader permissions,
  a clock and the semantics of zero_tail and close.
* [DEX and price](current_genesis.py) bind [the DEX record and rent](dex_creation.root)
  and [the authenticated mark and slot](oracle_mark.root) to 0 and 4.
  The rent calculation assumes the system and token program contracts.
  The price projection does not establish all funding and index arithmetic.
* [Portfolio visits](current_walk.py) bind [free capital after debt and locks](refresh_capital.root)
  and [the allocation after settlement](market_money.root) to 10 and 12.
  These claims use the stated callback results, ordered visits and sane records.
* [Order and position checks](current_offers.py) bind [the signing parties and
  preserved header fields](offer_parties.root) and [each market step](offer_order.root)
  for 11, 15 and 23. They assume successful callbacks and preservation by the
  matcher. The fill checks below cover separate economic effects. For 13, [the selected position](clear_lock.root) releases
  capital and updates margin totals under the position scan model.
* [Resolved claims](current_claims.py) bind 17 to [payment and redistribution](claim_settle.root)
  and [clearing twelve words of the selected position](claim_clear.root).
  The share calculation and other positions are checked in the source model.

* [General withdrawals](current_withdraw.py) check the literal amount and ALL,
  including zero capital for ALL. Each of eight slot predicates reads from the
  debited portfolio. The [contract](withdraw_margin.root) checks the owner,
  remaining margin and payment. The source proof uses the incoming
  `SumsExact` property to relate the stored total to current initial margins.
* [Funding](current_funding.py) checks quotient operands and carry on both sides
  of the market. [The keeper check](current_keeper.py) composes two oracle
  updates and rules out a second accepted price at the same slot.
* [Trade fills](current_trading.py) on 11 and 23 cover order checks, quoted
  limits, price differences, charged units and fees. [Equity](current_equity.py)
  covers loss booking, joint gains, lock top-ups, margin tests and final
  header writes. [Premium](current_premium.py) checks the fill adjustment and
  debt at the observed slot. [Takeover](current_takeover.py) covers quantity,
  position transfer and the fee on 15. The models require the stated position
  conversions, successful traversal and callback premises. Executing the
  external matcher remains outside these contracts.

### Acceptance and refusal

The `admission_selectors` field records bidirectional checks on the stated
source domains. Each compares the union of accepting Rootbit paths with
the generated source's guard, without assuming the call succeeds. The
output check remains conditional on success.

| Selectors | Boundary of the acceptance check |
|---|---|
| 0, 2 | DEX initialization and market creation, including account metadata. PDA and rent primitives or wide product terms come from the source models. |
| 4 | [Price.Works](current_price_call.py) threads the funding update and both index writes through one decoded price call. Products, Euclidean divisions and the premium sum use the named arithmetic premises. |
| 5, 14, 19, 22, 26, 27 | Fixed account roles, typed records and the declared signer policy. |
| 6, 8, 24 | Payment setup, deferred write permissions and the external SPL response. |
| 7 | Fixed account checks, ALL and payment capacity, composed with [the guard for each position](withdraw_position.root). Lookup and wide arithmetic use the source contracts. |
| 9, 21, 25 | Decoded guard and funded transfer. The backing terms use the checked quotient operands. |
| 13 | The selected row after first-match lookup. The source separately checks missing and duplicate IDs. |
| 16, 17 | Resolution and the selected claim. The source model handles the wide payoff and row erasure. |

The separate `stage_admission_selectors` field records bidirectional
comparisons within calls. These rely on consistent arithmetic intermediates
and traversal. They do not establish an end-to-end guard from raw inputs.

* [Portfolio 10 and 12](current_walk_call.py) check both visits, the first
  matching slot, booked gain and loss, loan repayment, lock filling, the
  closure decision, stale refusal and the terminal reduction over eight slots.
  [Forward substitution](walk_call_composition.py) compares 131 and 147 guard
  pairs respectively. The second pass uses the same inputs and the writes
  of earlier visits. Only successful prefixes supply inputs to later guards.
* [Calls 11, 15 and 23](current_offer_call.py) compare each group of explicit
  guards in the source. They include row capacity, basis conversion,
  settlement, margins, the takeover trigger and response validation on 23.
  [The control tree](offer_call_execution.py) keeps one state and the
  original order of branches and writes. Each guard is tied to the proved
  block or operand comparison that replaces it. This relies on shared
  computation of intermediate values. A supplied CPI response is an input.
  The external matcher is outside Core.

### Binding the three sufficient conditions

The typed trace in `bounded.json` contains a separate report per selector.
The [reservation check](current_reservations.py) instantiates both searches
on their actual byte arrays. It checks the first match, fallback address and
four key words on both portfolios. The low byte stays set until finish even
when a fill closes the position. The proof uses the rank in the ordered list
of passed markets, Sane at entry and the room implied by the relevant call.

The [paired induction](trade_join.py) and [operands](trade_full.py) follow
each of the 16 candidate visits, the two party orientations and the eight
finish visits. The closing implications use the aggregate of the same row
expressions. The mark-price reduction has its own premise. For 15 the
[scan](take_join.py), [eligible gains](take_gain.py) and [economic checks](take_full.py)
follow the single hit into the quantity and both purses. These proofs use
the projected record, division, margin and settlement lemmas. They do not
provide a single implication from the original call predicates to all guards.

[Trade forecasts](current_trade_forecast.py) use the original market funds,
the denominator after both bookings and the agreed signed position on
each of 16 visits. The price and size come from the returned quote on 23.
The same symbolic book supplies the eight cash tests and the eight closing
tests. Reductions at the mark use Ready alone for the debt test. One-unit
shortfalls are negative controls on the projected inequalities. The bridge
still uses the scalar booking, rounding, share and row-selection results.

[Takeover](current_takeover_total.py) follows the six share calculations,
the ordered split and each margin denominator into the cash tests on the
selected visit. It distinguishes complete removal from a partial transfer,
including a fractional remainder on a cut side.

### Record and history checks

The [price contract](price_authority.root) checks both alternatives of
[Never 8](https://github.com/aeyakovenko/percolator-lean/blob/be20f92b596b5ed8779714cc9aa4f4eb62838234/Percolator/Core/Audit/Never.lean).
For a market that exists before and after a step, the price, its slot and
both indices stay unchanged, or the active market's price key signs Op 4.
[The checker](current_price_history.py) reads destinations in the decoded
Rootbit IR across all selectors, including markets reached through a group.
It checks byte ranges against the record layout. A new account at 2 must
start with a blank marker. The market consumed by 26 does not survive.
For 4 the source checks supply the signature and old authority key. The two
new index values can be arbitrary for this particular promise.

This is a local result under the loader, storage, disjointness, rollback,
close and external program assumptions in `current-price-history.json`.
It does not construct the full `EntryStep` relation or prove reachability.

The remaining [Never](https://github.com/aeyakovenko/percolator-lean/blob/be20f92b596b5ed8779714cc9aa4f4eb62838234/Percolator/Core/Audit/Never.lean)
entries have local checks as well. The numbering below follows that page.

| Entry | Source checks | Main boundary |
|---|---|---|
| 1, 3 | [Vault signatures](current_signers.py), [unsigned portfolio steps](current_consent.py) | Account ownership, signer checks and external token behavior |
| 2a–2e | [DEX and market identity](current_lifetime.py), reuse of an address and a strictly later resolution slot | Induction on the record model under the stated lifetime and clock assumptions |
| 4, 10 | [DEX isolation and record membership](current_dex.py) | Requires the active position's market to belong to the same DEX in 13 |
| 5 | [Record and vault changes](current_vault.py) for all seven transfers, account creation, closure and resolution | Internal redistribution is checked separately under the visit and account assumptions |
| 6 | [Consent](current_growth.py) for position growth, including the named matcher and the losing side of a takeover | Valid position encoding, callback isolation and conversion bounds |
| 7 | [Lending limit](current_lending.py) for positive net advances after repayments | Ordered distinct visits and checked wide arithmetic |
| 9 | [Portfolio counts](current_counts.py), [trade counts](current_count_trade.py) and [resolved coverage](current_covered.py) | Incoming exact counts and sane positions, fixed unvisited rows and checked share division |

For 5 the [two portfolio visits](current_walk_cash.py), [trade ledger](current_trade_cash.py)
and [clearing, takeover and claim](current_internal.py) check redistribution
separately. The checks require correct visitation, account frames and the
stated settlement and conversion premises. On 23 the matcher must leave the
vault and unrelated records intact.

[The cross-margin contract](cross_total.root) checks the part of Headline 4e
that moves funds between the market and its loans. The visit checks include
repayment and zero change. The source checks also cover deposits, the signature
on 9 and the keyed buffer on resolution and claims. These checks still require
the reachability premises on market status and closures.

For 9 the quantities are long and short raw units and the active position
count. The coverage check uses the pre-distribution pool on resolution and
the floor of the fixed-ratio payment on a claim. A complete history proof
still needs a list containing every relevant portfolio exactly once and
preservation of the state assumptions by every permitted transition.

### Composing decoded entries

[history_members.root](history_members.root) removes the old contributions
and adds their replacements, separately for a watched group and a finite
superset containing the writers. Entries may have overlapping writers in
any order. The [induction](current_history_path.py) partitions the keys by
the two writer sets and one fixed membership, including the empty prefix.
Missing entries contribute zero. Excess coverage is allowed. The vault
clause uses OnlyItSigns.

[Specialization](current_history_terms.py) takes the formulas from the
successful observations before they are serialized. It checks the
antecedent of each instantiated implication up to equality symmetry and applies the substitution
to the native transition as well. The list in `current-history_path.json`
includes the single and paired counts, outstanding gains, payments,
locks, buffer and vault transfers. Tallies use mathematical natural sums
even when the native remaining guarantee has already reached zero.

[The exit proof](current_exit_closure.py) links the five counters that 13 writes to the admission of 16, the pending slot to claim,
the unsigned frame to the owner phase and the ALL withdrawal to close. It
uses a common map for repeated recipients. It relies on the unsigned
release witnesses and reached-record premises. The history checks still
need all the conditions of Sane and each required witness to hold on the
same reachable chain. No history flag is inferred from the list of proofs.

[The paired step](current_history_induction.py) uses a common choice of
participants for the two raw bases, active count, gains and protections.
It includes the debit to the losing position on 15. [The DEX exit
step](current_exit_induction.py) starts at resolved markets and composes
claims for eight physical rows with the signed withdrawal, allowing a
recipient to appear more than once. It assumes the earlier unsigned steps
have supplied those records.

[CoreHistory](CoreHistory.lean) checks a conditional induction on the
original Lean history constructors. MatchesOnBooks requires a matching
successful Core step on a state with Sane, exact counts and the conditional
vault guarantees. The induction recovers those inputs from each preceding
prefix using the upstream HistoryOps theorems, including reaping and time.
The dispatcher proof reads the first byte on a successful invocation and
reduces the forward direction to RowAgrees for each actual handler. For
NoRug, the same accepted run must preserve the committed accounts and
ordered CPI calls, including the signed withdrawal seen as an Attempt.
The three Tallied inductions preserve the same endpoints and exact charges.
Exit needs the reverse direction as well. ExitStep.Back asks for the
successful unsigned steps, owner payments, sweep and closure used in the
seven witness constructions. The specialized statements are checked against
the audit and use the original reference proofs.

The Rootbit entrypoint, RowAgrees for its rows and the reverse witnesses
remain open. The scalar and row checks do not discharge those hypotheses.

### Evidence

The generated project artifact includes the contracts and a [per-selector
index](current_contracts.py) in `current-contracts.json`. It lists the upstream
audit file and declaration names, observed fields, signers, hashes and checked
postconditions. [The cross-reference](contract_targets.json) links each
contract to entries in the elaborated audit inventory. Generation checks
the set of contract files. Enumeration checks every target name. A related
entry may have additional clauses or witnesses outside the contract. The full
declarations are not proved by checking the labels. See `current-source.json`,
`current-payout.json` and `current-walk.json` for details of the models and
verifier results. These source checks give no additional Lean theorem counts.

## What to count

* `core-targets.json` lists the propositions from the actual elaborated audit pages.
  At this revision there are 168 Core entries. The operation pages have 119,
  history pages have 43, and six concern dispatch, input checks, keepers and
  shared definitions. The list includes named conjunctions and examples.
  Each entry lists its related Rootbit contracts. An empty list means that no
  native contract is indexed there. Three cross-program conjunctions are separate. These counts describe the
  specification and give no proof credit.
* `CoreListed.lean` proves the success restriction on the generated dispatch table
  with arbitrary handlers. The generator separately checks how the linked prefix
  reads the selector. This says nothing about successful handlers' effects.
* `CoreExit.lean` uses the reference witnesses of `Exit.AlwaysCanClose`.
  On those same decoded calls, 7 and 19 satisfy the projected source guards.
  The withdrawal uses the free capital at execution, including zero. A literal
  zero request still fails. The close uses the state after the withdrawal.
  The proof preserves the original owner, token, rent and capacity conditions.
  The loop's settlement and pricing predicates come from the audit. The source
  model checks the scan separately. The initial margin statement uses
  reachability on the reference chain. The witnesses still execute on Lean Core.
* `CorePortfolio.lean` checks portfolio creation (5) and matcher selection
  (22), including the reference examples, position slots and data fields.
* `WindDown.lean` checks the decoded guards for 14 against `WindDown.Allowed`.
  On a loaded market the checked unsigned clock calculation returns exactly
  the market record produced by an accepted reference call.
* The other close projections in `CoreExit.lean` check the stored rent recipient
  for 26 and a distinct writable recipient without a signature for 27. The
  latter requires the four bankruptcy bytes to encode exactly one. The
  examples for 19 and 26 come from `OwnerExamples`.
* `CoreBuffer.lean` checks the decoded payment predicates for 9, 21 and 25
  against `PotPayout.Call.Allowed`. It uses the source model's key and balance
  offsets, the branch extracted for 25 and typed arithmetic for 9 and 21.
  It checks the predicted debits and payment amounts against reference effects,
  with token readiness and transaction setup required for success as upstream.
  These projections trust the source readers. They do not interpret CPI execution.
* [Withdrawal checks](current_payout.py) cover 9, 21 and 25 in a typed account
  model. The whole bankruptcy buffer stays while either side has units without
  contracts. [Liquidation checks](current_walk.py) cover the close branch of 12
  after settlement. If the remaining contracts are too few on either side, an
  active market with buffer left sets both contract counts to zero. The exact
  assumptions and exclusions are recorded with each check.
* [History transport](CoreHistory.lean) connects accepted steps with the same
  ordered calls and resulting chain to histories, including cleanup and time.
  It specializes to `CountsAreExact` and `FundingUnderTheCap` under a local
  simulation and the corresponding reference theorem. [Vault preservation](VaultHistory.lean)
  also needs local obligations. These implications are conditional.
* [Signed replay](../.github/workflows/lean-reference.yml) uses Core compiled
  with upstream `--certify` and verifies its digest against `programs.json`.
  The continuous ledger, seeded boundary cases and rollbacks are concrete witnesses.
  [Owner exits](../tests/test_current_exit.py) include an exit signed before
  a third party deposits and a withdrawal rolled back by a failed close.
  The exit run has three successful closures and four expected rollbacks.
  Separately the main ledger commits 82 of 87 transactions and rolls back five.
  The bankruptcy buffer cases commit nine of twelve and roll back three.

## Remaining work

Each claim about accepted or refused calls, results, account changes, CPI effects
and successful examples must be established for the port on the domain of that
claim. Each history promise can be proved directly. Reusing a reference proof
through the optional transport lemmas still requires simulation of the relevant
steps. Existence and exit claims also need witnesses in the port. A bounded
replay cannot supply these premises. Keep the exact Solana
assumptions in [section 4](https://github.com/aeyakovenko/percolator-lean/blob/be20f92b596b5ed8779714cc9aa4f4eb62838234/AUDIT.md#4-what-is-assumed-about-solana).
Only `propext`, `Classical.choice` and `Quot.sound` are allowed in Lean proofs.
The model excludes compute units. A kernel certificate of the whole compiled
Core binary is open upstream and outside the present source-level target.

---

# Historical Core abe5eed and its 24-operation port

This experimental project targets [Core's own promises and assumptions](https://github.com/aeyakovenko/percolator-lean/blob/abe5eed176d2a18e48cf4c430c3c76d571fc74ee/AUDIT.md).
Keep it off production networks. The 23-operation comparison below is historical.

| Input | Revision or exact artifact |
|---|---|
| Profile base | [c181504](https://github.com/aeyakovenko/percolator-lean/tree/c181504fb2c70973228c80f42039c1ab40f8b41e) |
| Lean source and audit | [abe5eed](https://github.com/aeyakovenko/percolator-lean/tree/abe5eed176d2a18e48cf4c430c3c76d571fc74ee) |
| Unified Rootbit compiler and verification VM | [a66f656](https://github.com/SrMessiSOL/rootbit/tree/a66f6565d4667b5d0f6ad265cfb5f8d6a6551c47) |
| Lean Core | 260,200 bytes · `4bb51399a2b554d185b2802cb9fbe683bf9bbc5d86d276ca96e814b7717ffdf8` |
| Generated Rootbit program | 547,152 bytes · `8fbc00eabf74dbf0906be76ce949e99c8fb818725da3f4e6e6e10fabb9fd1e38` |

## Reproduce the abe5eed comparison

Use the three GitHub Actions workflows below. The [generation job](../.github/workflows/lean-unified.yml)
checks out the port, `lean-reference` at the profile base, `lean-latest` at the
reviewed Lean revision, and `rootbit` at the producer revision. In that workspace
the strict build uses Python 3.13, assertions enabled and the pinned dependencies.

```sh
export ROOTBIT_HOME="$PWD/rootbit"
python -m pip install --no-deps --only-binary=:all: --require-hashes \
  -r rootbit/tools/security/z3.lock -r rootbit/tools/security/litesvm.lock
python -I port/lean_core/build_port.py lean-reference --candidate lean-latest -o current
echo "8fbc00eabf74dbf0906be76ce949e99c8fb818725da3f4e6e6e10fabb9fd1e38  current/program.elf" | sha256sum -c -
python -I port/lean_core/audit_index.py lean-latest current --current
python -I port/lean_core/certify_dispatch.py lean-latest current
```

The CLI checks changes to the base schemas before reading the candidate's
dispatcher, records and implementations. Its strict candidate mode forbids
manual fallback and additional modules. The build contains 24 bindings and
23 distinct source files because deposits into insurance and buffer share
one source. The [kernel workflow](../.github/workflows/lean-elaborated-candidate.yml)
checks all elaborated dispatch rows and selected CPI data flows independently.
The CLI still translates a reviewed source subset using explicit profiles.

The [reference workflow](../.github/workflows/lean-reference.yml) builds Lean
4.36.0 Core with lean-svm 8393f43 and upstream `--certify`, or restores that
build from the revision cache. Each run checks size, digest and programs.json.
It builds the Rootbit image again, checks the same digest and replays identical
signed transactions in isolated LiteSVM banks. No external funds or RPC.

## What the 24-operation evidence covers

| Artifact | Claim and boundary |
|---|---|
| `current-core/project/review-index.json` | Every selector maps to its Lean implementation, named promises, generated source and linked IR. The index gives locations, not proof credit. |
| `current-core/project/only-listed.json` | Exact PC-zero scanner, loop progress, all 24 mismatch jumps and a nonzero exit for empty instructions and the other 232 bytes. Assumes valid serialized loader records. It says nothing about success of a listed operation. |
| `current-certificates/current-evidence.json` | 18 fixed ABI scopes across selectors 2, 5, 14, 16, 19, 22, 26 and 27. Checks admission in both directions, effects and events on the supplied ELF. Three closure contracts additionally check exact first errors for distinct accounts and recipient data sizes 0, 3 and 128. Resolve has an additional one-step balance lemma. |
| `current-sources` job and `current-core` walk reports | Conditional source checks cover initialization, pricing, credits, withdrawals, walks, clearing, claims, grouped trade and takeover control. The checks use explicit premises on loaded accounts, arithmetic, settlement, callback results and external programs. |
| `current-differential` | The 86-transaction control overlaps the 87-transaction public-exit history. The latter covers all 24 operations, 82 commits and five rollbacks. Only this history contributes to `history-costs.json`. Separate seeded tests cover liquidation boundaries, funded rescue, SPL receipts, account aliasing and dispatch. |
| `current-differential/ledger-history.json` | A separate observer of the signed messages, SPL receipts, gross transfers, authorizations, pre/post ledger hashes and exact position counts in both banks. Observations are at transaction boundaries and cover this complete fixture only. |
| `current-source-reports/mixed-history.json` | Conditional composition of the local money projections. The generation, per-family reports, exact ELF and required fixed scopes are bound together by `current_evidence.py`. |
| `vault-kernel.txt` in the kernel export | Lean checks [VaultHistory.lean](VaultHistory.lean) against the pinned upstream audit definitions and prints the dependencies of the theorems. |

Selector 12 can remove a position with a thin lock under the new settlement
conditions. Selector 27 can then pay out the full portfolio rent to a distinct
writable account, without either account signing. It requires a bankruptcy
word equal to one, four empty balances and all eight slots inactive. A deposit
or withdrawal clears the word. Duplicate accounts fail at entry with code 1
before the body-level distinctness test. The previous build returned 109.

### Accounting over histories

For one DEX, paid money includes capital and locked margin in portfolios,
and realized pool, insurance, buffer and accrued rewards in markets. Unpaid
gains and fronted insurance are excluded to avoid counting the same money
twice. Account rent is denominated in SOL and is tracked separately.

The Lean proof uses upstream `owedBy`, `signedAway`, `VaultCovers` and
`HistoryPath`. Given a duplicate-free touched set whose increase in paid
money is bounded by the vault increase, and no increase outside that set,
coverage extends to every finite duplicate-free selection of accounts.
The proof allows a reserved surplus and changes of the touched set between
calls. A separate local bound checks the vault decrease against losses
authorized by pre-state signers. The gross bound sums step decreases, so a
later deposit cannot compensate for an unauthorized withdrawal. The
no-signers corollary requires an empty signer list at every Core entry.
An absent portfolio owner alone does not satisfy that premise.

The bridge from Core takes `RecordsFollowTheVault` and
`VaultFallsOnlyForSigners` as hypotheses. The general path theorem requires
preservation of the chosen state invariant, including account cleanup and
clock steps. It does not assume a particular history length or number of keys.

For Rootbit, the solver checks a finite-ledger model under the assumptions
in each report. Starting with a covered ledger, the difference between
vault tokens and paid money remains the initial reserve plus any external
donations. The solver counts withdrawal authorizations on transfer steps.
The Lean bound and fixture observer also count signed decreases on internal
trades, so their upper bound can be higher than the amount withdrawn.
Transaction failure restores the entry snapshot by assumption.
The following table identifies the local arguments used in the induction.

| Operations | Local check | Main boundary |
|---|---|---|
| 0, 2, 5 | Fresh vault and records start empty | Fresh addresses, classic token initialization and exact zero fill |
| 4, 14, 22 | Parsed stores preserve paid fields | Valid layouts, clock and role isolation |
| 6, 7, 8, 9, 21, 24, 25 | The amount credited or debited matches the transfer and the signing authority on withdrawals | Successful funded SPL transfer, token semantics and lookup assumptions |
| 10, 12 | Settlement, release and lock changes conserve cash over both passes | Correct callbacks, complete visits, valid initial locks and checked arithmetic |
| 11, 15, 23 | Fill cash, fees, deferred gains and taker compensation | Scalar settlement model, stable tables and isolated matcher |
| 13, 16, 17 | Clear, redistribute pool and claim without changing the total | Indexed lookup and successful arithmetic on distinct records |
| 19, 26, 27 | The retirement guards imply zero remaining paid money | Proved recipient lengths and fixed loader scopes |

There is no general refinement theorem connecting every executable path
to these models. The fixture observer checks both implementations separately
on the same signed transactions. Its results cannot discharge a universal
premise about callbacks, arbitrary programs or all reachable protocol states.

### Cost on the 87 signed messages

| Program | ELF bytes | CU on commits | CU on rollbacks | Total CU |
|---|---:|---:|---:|---:|
| Lean reference | 260,200 | 185,487 | 23,689 | 209,176 |
| Rootbit control | 581,920 | 298,094 | 33,825 | 331,919 |
| Rootbit with register options | 547,152 | 280,126 | 31,952 | 312,078 |

The candidate applies a single set of compiler flags to every route, including
frame registers, compact words, scalar cleanup, bounded ratios and CPI slots.
The comparison rebuilds the control from the same sources and checks its
original digest `6ee612a039bb204731844fb82b59a3b64ea6d219e169282a37322cc59c5f57ad`.
The selected image must match the strict CLI output byte for byte. On these
messages 77 costs fall and 10 stay unchanged. The candidate still consumes
49.2% more CU than Lean and occupies 2.10 times the space.

See `profile-screen/results.json` in the differential artifact for the ten
probes and the per-message costs. The verifier rejected both dispatch
profiles during read checks and the outlining profile during loop checks.
No rejected image is replayed or eligible for selection. Every admitted
image goes through the full link checker, dispatcher proof and comparison
with both the control and Lean. Only the selected image is submitted for
fresh fixed-scope machine certificates.

The current work leaves full reachable-history proofs, including Headline,
Never, Exit and NoFreeRide, arbitrary external calls and complete compiler
refinement open. None of the scope counts establishes formal parity.

## Historical comparison at 521fd3c

The rest of this file describes the separate 20-of-23 milestone at
[89faf3d](https://github.com/SrMessiSOL/percolator-rootbit/tree/89faf3de5f5f736fef975a72332deef7a557d4c8).
Use that checkout to reproduce these older commands and figures.

This is the experimental Core port. Do not use it with real funds.
The [upstream review guide](https://github.com/aeyakovenko/percolator-lean/blob/c181504fb2c70973228c80f42039c1ab40f8b41e/AUDIT.md)
defines the program, its promises and the hypotheses for each promise.
The acceptance target is parity with those statements and their scope.
A successful replay, a generated handler, and a proof have separate meanings.

## Pinned inputs

| Input | Revision |
|---|---|
| Percolator Core | [521fd3c22984bb6dfc2274e93d0501729fb761ca](https://github.com/aeyakovenko/percolator-lean/tree/521fd3c22984bb6dfc2274e93d0501729fb761ca) |
| Core review guide | [c181504fb2c70973228c80f42039c1ab40f8b41e](https://github.com/aeyakovenko/percolator-lean/tree/c181504fb2c70973228c80f42039c1ab40f8b41e) |
| lean-svm | [8393f43f591e5caf7a0b4e68725d0d231bc7bc44](https://github.com/aeyakovenko/lean-svm/tree/8393f43f591e5caf7a0b4e68725d0d231bc7bc44) |
| Lean | 4.36.0 |
| Shared Rootbit with linked proof support | [449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a](https://github.com/SrMessiSOL/rootbit/tree/449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a) |
| Unified CLI and SDK compatibility build | [8e9d1820617833bec9a7260a8fb23917e7ae7504](https://github.com/SrMessiSOL/rootbit/tree/8e9d1820617833bec9a7260a8fb23917e7ae7504) |
| Linked-client compiler compatibility build | [542e5aa8ab029565c204ae90226eac12cf3fa593](https://github.com/SrMessiSOL/rootbit/tree/542e5aa8ab029565c204ae90226eac12cf3fa593) |

The comparison job checks that the review revision changes only AUDIT.md and OPS.md
relative to the compiled commit. All three Rootbit revisions are experimental. The CLI and SDK line and the linked verifier
have separate commits. CI compares the first two emitted files directly and independently verifies the third against the pinned digest. The compiler is external
to this repository. No language syntax, backend or optimizer is added by this port.

The [reference workflow](../.github/workflows/lean-reference.yml) builds the pinned
entry point with upstream `--certify`. On every run it checks the published size and
SHA-256 in programs.json. The checked-in [ELF](fixtures/core-521fd3c.elf) came from
[the independent build](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52868761012).
It is used only as a comparison executable. The old chain fetch script and prior
benchmark tables apply to [84c1302](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).

The market account now has 472 bytes. The wind-down slot is at byte 456 and the
minimum buffer share is at 464. CreateMarket expects 217 instruction bytes.
Resolution needs a later slot, including after forced wind-down. The new backing
conditions for insurance and buffer payouts apply to this reference.

## Run the project

Use [Unified Core 521fd3c](../.github/workflows/lean-unified.yml) on the experimental
branch. It checks out all inputs, installs the locked solver and LiteSVM wheels,
and produces a unified-report artifact. Python 3.13 runs with assertions enabled.
The following commands correspond to that job, from the application checkout.
Use clean sibling checkouts at the revisions above and fresh output directories.

```sh
export ROOTBIT_HOME="$(cd ../rootbit && pwd)"
python -m pip install --no-deps --only-binary=:all: --require-hashes \
  -r "$ROOTBIT_HOME/tools/security/z3.lock" -r "$ROOTBIT_HOME/tools/security/litesvm.lock"
python -I tools/port_cli.py project lean_core/port-project.json ../lean-reference \
  --additional port-payouts.json --additional port-tuple-candidate.json --additional port-walk.json \
  --inventory -o inventory
python -I lean_core/build_port.py ../lean-reference --allow-partial -o mixed-build
python -I lean_core/integrated.py --output control.elf --costs costs.csv
```

The first command after installation creates the translated sources and
`inventory.json`. The second uses the same project and Rootbit's standard linker,
retaining the application ABI policy from [integrated.py](integrated.py). Its
`build.json` identifies the manual rows, source and typed IR digests, linked
locations, compiler revision and ELF hash. A partial executable is always named
`partial.elf`. Without the explicit partial option either command refuses missing
rows before creating an output directory. No default body or success stub is emitted.

The importer recognizes a checked source-text subset of the pinned LeanSVM DSL.
Profiles specify exported names, roles, layout aliases and ABI error mappings.
It relies on the pinned Lean declarations and import semantics. The elaborated
kernel graph is an independent check of the program and its CPI operands.
It does not yet drive end-to-end generation of all handler bodies.

## Read the evidence

| ELF | Bytes | SHA-256 |
|---|---:|---|
| Lean | 255712 | `2a94fa018410792e97ab8cd5bef1de4267a45a4d18a7608510ac08040ef2ff89` |
| Integrated Rootbit control | 282248 | `9c14796772ab896597461f9385d99ab749ca55845950a0ddbb527a927ecfeae7` |
| Field ranges control | 277552 | `b0a2a978613db30b797d1fd90cf6cb1a4da6151d292ea614309def9cf2752af2` |
| Earlier CLI with five manual operations | 316264 | `e78d58c7c9b39e9f4fb93f0537ab13b8ee32b5ffb773439e492107ad55602005` |
| CLI with three manual operations | 377488 | `75b707b2f642bcf606517263afee20149c0746a46d03d6180636df294624dada` |

The unified-report artifact includes `verification-summary.json`. Each row links the
source definition, upstream review page, typed IR binding where available, and
the independently checked machine scopes. Each claim is limited to the hypotheses
of the corresponding proof. The CLI requires all translations in strict mode.
Formal parity remains a separate review decision.

The 13 base translations reproduce the field ranges control byte for byte.
The four signed payouts, price update and the two portfolio walks are independent generated implementations.
Their combined image is larger. The two-pass implementation repeats the settlement
calculations. At the 200,000 CU ceiling on the signed two-owner refresh, Lean used
11,102 CU and the generated Rootbit route used 22,524 CU. This is one case from
[the controlled replay](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52875281283/job/163690430070). The current work measures correctness and does
not establish a performance advantage.

| Selectors | Generated input | Evidence and open work |
|---|---|---|
| 0 | Token account creation | Source checks assume funded existing accounts, a non-native mint, canonical PDA, and the System and classic SPL contracts. Initialization, signer, rent and rollback probes are separate. |
| 2 | Record constructor | Checked-source arithmetic, writes and event. The additional machine-code proof exceeded its symbolic path budget. |
| 4 | Imported tuple-valued arithmetic | 86 signed price histories including 23 rejections. Admission prefix, frame, price, slot and event checked. Funding checked on six input families. General funding equivalence remains open. |
| 5, 14, 16, 22 | Portfolio creation, wind-down, resolution, matcher choice | Fixed-ABI machine contracts cover admission in both directions, effects and events. See individual metadata sizes and clock hypotheses. |
| 6, 8, 24 | Checked credits | Typed source and classic SPL transfer obligations under declared account and external payment assumptions. |
| 7 | Trailing account lookup and signed payout | 79 withdrawal histories including active legs. Row-wise admission assumes the lookup contract. Reachable portfolio proof remains open. |
| 9, 21, 25 | Three distinct generated signed payouts | 117 payout histories. Reference-specific backing, signature and classic SPL assumptions are explicit. |
| 13, 17 | Indexed first-match close and claim | Indexed source checks under the loader and arithmetic assumptions in each proof. |
| 19, 26 | Dispatched account closures | Source closure proofs and 95 signed cases. Both bodies require the dispatcher. |
| 10, 12 | Two-pass Walk, nested records and Scalar callbacks | Both passes, conditional writes and sums come from the Lean modules. WholePortfolio, the exact closure rule and history proofs remain open. |
| 11, 15, 23 | Partial OfferCall extraction | Wire rows, individual look callbacks and a separate matcher call fragment. Fills, takeover, external matcher behavior and final updates still need end-to-end lowering. |

[Walk accounting](source_walk.py) checks the ordering, solvency decision and
sums under the contracts of the two callbacks. The callbacks themselves
are translated and tested. An independent proof of their formulas remains open.
The [matcher CPI fragment](../tools/port_offer_cpi.py) binds the request header,
access flags, writable answer account and response checks. It does not certify
an external matcher. The [first-pass generator](../tools/port_offer_views.py)
works on already located positions. It cannot stand in for the full group loop.

[Review index](audit_index.py) maps all 23 entries to the implementation hashes
and named propositions from the upstream guide. This is a reading index.
[Snapshot checks](history_promises.py) cover portfolio margin sums, recorded
money and vault coverage in enumerated local histories. [Wind-down induction](wind_history.py)
models a projection and requires correspondence with concrete transitions.
Full history obligations in Headline, Never and Exit, including all reachable states,
and complete external call semantics remain open.

[The continuous history](economic_path.py) has 86 transactions, 82 commits and
four rollbacks. The same signed transactions run against the independent Lean
binary and the compared Rootbit images. Every selector succeeds at least once.
Count the suites separately because some cases overlap across suites. Oversized
transactions remain labeled VM-only or excluded from wire claims.

The [upstream boundary](https://github.com/aeyakovenko/percolator-lean/blob/c181504fb2c70973228c80f42039c1ab40f8b41e/AUDIT.md#L125-L150)
distinguishes source theorems, native compilation checks and kernel verification
of deployed bytes. Independent linked checks here are additional scoped evidence.
No complete machine-level theorem is claimed. Keep failed or unknown obligations
visible and recheck contracts against each distinct ELF.
