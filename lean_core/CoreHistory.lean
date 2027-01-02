import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.NoRug
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.CloseAnytime
import Percolator.Core.Proofs.GainsTable
import Percolator.Core.Proofs.DeadSideEnds
import Percolator.Core.Proofs.EverybodyOutDeadMarket
import Percolator.Core.Proofs.EverybodyOutDex

/-! Conditional transport of Core history promises. The candidate entrypoint
must model the actual port. This file supplies neither that model nor a proof
of its local simulation. The reachable-prefix induction below uses the
audited HistoryOps proofs at each prefix of the same history. -/

set_option autoImplicit false
namespace Rootbit.CoreHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions

abbrev EntryPoint := Ptr → SolanaM Unit

def withProgram (dep : Deployment) (p : EntryPoint) : Deployment :=
  { dep with entrypoint := p }

/-- The remaining local obligation for a port p and reference q. Every
accepted invocation must be reproducible with exactly the same input,
ordered CPI calls and committed chain. This includes all the policies and
runtime checks in EntryStep. Failed invocations have no history entry. -/
def Simulates (p q : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (a : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (calls : List CpiCall) (b : Chain),
    EntryStep (withProgram dep p) a (.ours ms sg ix calls) b →
    EntryStep (withProgram dep q) a (.ours ms sg ix calls) b

variable {p q : EntryPoint}

theorem entryStep (h : Simulates p q) (dep : Deployment) (a : Chain) (e : TxEntry) (b : Chain) :
    EntryStep (withProgram dep p) a e b → EntryStep (withProgram dep q) a e b := by
  cases e with
  | ours ms sg ix calls => exact h dep a ms sg ix calls b
  | other pid =>
    intro step
    cases step with
    | other different rules clock => exact .other different rules clock

/-- The entry relation can include a guard, as in FundingUnderTheCap.
Keep the same intermediate states, cleanup steps and changes of slot. -/
theorem mapPath {R S : Chain → TxEntry → Chain → Prop}
    (move : ∀ a e b, R a e b → S a e b) {a b : Chain} {es : List TxEntry}
    (path : HistoryPath R a es b) : HistoryPath S a es b := by
  induction path with
  | nil c => exact .nil c
  | entry step _ ih => exact .entry (move _ _ _ step) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

theorem historyIff (forward : Simulates p q) (backward : Simulates q p)
    (dep : Deployment) (a : Chain) (es : List TxEntry) (b : Chain) :
    HistoryPath (EntryStep (withProgram dep p)) a es b ↔
    HistoryPath (EntryStep (withProgram dep q)) a es b :=
  ⟨mapPath (entryStep forward dep), mapPath (entryStep backward dep)⟩

theorem mapReached (h : Simulates p q) (dep : Deployment) (c : Chain) :
    Reached p (withProgram dep p) c → Reached q (withProgram dep q) c := by
  rintro ⟨_, nonSystem, start, es, fresh, path⟩
  exact ⟨rfl, nonSystem, start, es, fresh, mapPath (entryStep h dep) path⟩

theorem reachedIff (forward : Simulates p q) (backward : Simulates q p)
    (dep : Deployment) (c : Chain) :
    Reached p (withProgram dep p) c ↔ Reached q (withProgram dep q) c :=
  ⟨mapReached forward dep c, mapReached backward dep c⟩

/-- Recover the deployment equality from Reached itself. The caller need
only supply the deployment that occurs in the original promise. -/
theorem transfer (h : Simulates p q) {dep : Deployment} {c : Chain}
    (seen : Reached p dep c) :
    Reached q (withProgram dep q) c ∧
    ∀ a e b, EntryStep dep a e b → EntryStep (withProgram dep q) a e b := by
  have installed : withProgram dep p = dep := congrArg (withProgram dep) seen.1.symm
  have start := mapReached h dep c
  have step := entryStep h dep
  rw [installed] at start step
  exact ⟨start seen, step⟩

/-- Never.CountsAreExact with the entrypoint left open. -/
def CountsAreExactFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached entry dep c →
    Exact.ExactCounts c dep.progId dex

theorem countsAreExact (h : Simulates p Percolator.Core.program)
    (reference : Never.CountsAreExact) : CountsAreExactFor p := by
  intro dep c dex seen
  exact reference (withProgram dep Percolator.Core.program) c dex (transfer h seen).1

open Percolator.Core.Audit.Headline (Uncut fundingTaken fundingOwedBy)

/-- Headline.FundingUnderTheCap with the entrypoint left open. -/
def FundingUnderTheCapFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry)
    (highest : Nat) (side : UInt8), Reached entry dep c → MarketOf c dep.progId dex k →
    HistoryPath (fun a e b => EntryStep dep a e b ∧ Uncut (marketAt a k) ∧
      (marketAt a k).markPrice.toNat ≤ highest) c es c' →
    MarketOf c' dep.progId dex k → (marketAt c' k).marketId = (marketAt c k).marketId →
    (fundingTaken (marketAt c' k) side - fundingTaken (marketAt c k) side) * (Cranks.Price.perUnit : Int) ≤
      highest * (fundingOwedBy (marketAt c k) side c.slot.toNat +
        (Funding.top (marketAt c k) * (c'.slot.toNat - c.slot.toNat) : Nat))

theorem fundingUnderTheCap (h : Simulates p Percolator.Core.program)
    (reference : Headline.FundingUnderTheCap) : FundingUnderTheCapFor p := by
  intro dep dex k c c' es highest side seen before path after sameId
  obtain ⟨start, move⟩ := transfer h seen
  refine reference (withProgram dep Percolator.Core.program) dex k c c' es highest side
    start before ?_ after sameId
  refine mapPath ?_ path
  intro a e b step
  exact ⟨move a e b step.1, step.2⟩

-- Check the specializations against the pinned audit statements.
example : CountsAreExactFor Percolator.Core.program = Never.CountsAreExact := rfl
example : FundingUnderTheCapFor Percolator.Core.program = Headline.FundingUnderTheCap := rfl

/-! A sufficient local simulation on valid books only. This is weaker
than asking for agreement on arbitrary corrupt records. The induction
constructs the reference history and obtains the state premises for
the next call. In particular operation 13 gets sanity for every DEX. -/

def Books (dep : Deployment) (c : Chain) : Prop :=
  (∀ dex, Sane c dep.progId dex) ∧
  (∀ dex, Exact.ExactCounts c dep.progId dex) ∧
  ∀ dex, DexOf c dep.progId dex →
    let vault := (dexAt c dex).vaultPda
    OnlyItSigns dep vault → Headline.VaultIsThere c dex ∧ VaultCovers c dep.progId dex vault

abbrev referenceDep (dep : Deployment) := withProgram dep Percolator.Core.program

theorem booksOfPrefix {dep : Deployment} {c : Chain}
    (r : Reached Percolator.Core.program (referenceDep dep) c) : Books dep c :=
  ⟨(Percolator.Core.Proofs.Never.reached_sane Percolator.Core.Proofs.Never.opsStep r).2,
   fun dex => Percolator.Core.Proofs.Never.countsAreExact (referenceDep dep) c dex r,
   fun dex isDex => (Percolator.Core.Proofs.Never.staysSane (referenceDep dep) c dex r isDex).2⟩

def MatchesOnBooks (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (a b : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (calls : List CpiCall),
    dep.entrypoint = entry → Books dep a →
    EntryStep dep a (.ours ms sg ix calls) b →
    EntryStep (referenceDep dep) a (.ours ms sg ix calls) b

theorem prefixStep (h : MatchesOnBooks p) {dep : Deployment} (installed : dep.entrypoint = p)
    {a b : Chain} {e : TxEntry} (r : Reached Percolator.Core.program (referenceDep dep) a)
    (one : EntryStep dep a e b) : EntryStep (referenceDep dep) a e b := by
  cases e with
  | ours ms sg ix calls => exact h dep a b ms sg ix calls installed (booksOfPrefix r) one
  | other pid =>
    cases one with
    | other different rules clock => exact .other different rules clock

theorem advance {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (r : Reached Percolator.Core.program dep a) (path : HistoryPath (EntryStep dep) a es b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, start, before, fresh, prefixPath⟩ := r
  exact ⟨entry, ne, start, _, fresh, Percolator.Core.Proofs.Never.path_append prefixPath path⟩

theorem replayPrefix (h : MatchesOnBooks p) {dep : Deployment} (installed : dep.entrypoint = p)
    {a b : Chain} {es : List TxEntry} (path : HistoryPath (EntryStep dep) a es b)
    (r : Reached Percolator.Core.program (referenceDep dep) a) :
    HistoryPath (EntryStep (referenceDep dep)) a es b := by
  induction path with
  | nil => exact .nil _
  | entry one _ ih =>
    have step := prefixStep h installed r one
    exact .entry step (ih (advance r (.entry step (.nil _))))
  | reap _ ih => exact .reap (ih (advance r (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (advance r (.time slot accts (.nil _))))

theorem reachedOnBooks (h : MatchesOnBooks p) {dep : Deployment} {c : Chain}
    (r : Reached p dep c) : Reached Percolator.Core.program (referenceDep dep) c := by
  obtain ⟨entry, ne, start, es, fresh, path⟩ := r
  have initial : Reached Percolator.Core.program (referenceDep dep) start :=
    ⟨rfl, ne, start, [], fresh, .nil _⟩
  exact advance initial (replayPrefix h entry path initial)

theorem booksReached (h : MatchesOnBooks p) {dep : Deployment} {c : Chain}
    (r : Reached p dep c) : Books dep c :=
  booksOfPrefix (reachedOnBooks h r)

def StaysSaneFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached entry dep c →
    DexOf c dep.progId dex →
    let vault := (dexAt c dex).vaultPda
    Sane c dep.progId dex ∧
    (OnlyItSigns dep vault → Headline.VaultIsThere c dex ∧ VaultCovers c dep.progId dex vault)

example : StaysSaneFor Percolator.Core.program = Headline.StaysSane := rfl

theorem staysSaneOnBooks (h : MatchesOnBooks p) : StaysSaneFor p := by
  intro dep c dex reached isDex
  have allBooks := booksReached h reached
  exact ⟨allBooks.1 dex, allBooks.2.2 dex isDex⟩

/-! Reduce history transport to successful calls of individual rows.
The table and handler semantics still have to come from the port.
The local obligation observes the committed accounts and the ordered
CPI calls. It imposes no equality on scratch memory or failure codes. -/

/-- Compare a successful invocation on the very same transaction input
and with the same CPI environment. As for Attempt.ok, the invocation
need not be an authorized entry in a history. -/
def AgreesOnBooks (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (a : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : LeanSVM.Verify.Handler.ReturnData) (post : SvmState),
    Books dep a → CpiPolicyNested dep.progId cpi → AgaveTxBounds a ms sg ix → PinnedUnlinked linked →
    entry ACC_MEM_LO (LeanSVM.Verify.Handler.start a ms sg ix dep.progId cpi linked returns) = .ok () post →
    EndAccepted a ms sg dep.progId post →
    ∃ other : SvmState,
      Percolator.Core.program ACC_MEM_LO
        (LeanSVM.Verify.Handler.start a ms sg ix dep.progId cpi linked returns) = .ok () other ∧
      other.cpiCalls = post.cpiCalls ∧ EndAccepted a ms sg dep.progId other ∧
      commitIx a ms sg other = commitIx a ms sg post

/-- EntryStep.ours supplies the authorized signers and the recorded
calls. Rebuild that constructor with the reference execution. -/
theorem matchesOfAgrees (h : AgreesOnBooks p) : MatchesOnBooks p := by
  intro dep a b ms sg ix calls installed books one
  cases one with
  | @ours _ _ _ _ cpi linked returns post policy signed bounds unlinked ok recorded accepted =>
    rw [installed] at ok
    obtain ⟨other, run, order, final, committed⟩ :=
      h dep a ms sg ix cpi linked returns post books policy bounds unlinked ok accepted
    rw [← committed]
    exact .ours (cpi := cpi) (linked := linked) (returns := returns) (post := other)
      policy signed bounds unlinked run (order.trans recorded) final

/-- The operation is determined by the bytes, even when an instruction
has additional fields. The reference row must accept this same wire. -/
def RowAgrees (op : UInt8) (candidate reference : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (a : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : LeanSVM.Verify.Handler.ReturnData) (post : SvmState),
    Books dep a → CpiPolicyNested dep.progId cpi → AgaveTxBounds a ms sg ix → PinnedUnlinked linked →
    0 < ix.size → byteArrayRead ix 0 = op →
    candidate ACC_MEM_LO (LeanSVM.Verify.Handler.start a ms sg ix dep.progId cpi linked returns) = .ok () post →
    EndAccepted a ms sg dep.progId post →
    ∃ other : SvmState,
      reference ACC_MEM_LO (LeanSVM.Verify.Handler.start a ms sg ix dep.progId cpi linked returns) = .ok () other ∧
      other.cpiCalls = post.cpiCalls ∧ EndAccepted a ms sg dep.progId other ∧
      commitIx a ms sg other = commitIx a ms sg post

/-- Invert the successful dispatch without forgetting EndAccepted or
the CPI trace. The reference dispatch chooses the row for that byte.
Requiring the selector list also rules out a truncated candidate table. -/
theorem agreesOfRows {table : CheckedDispatch.OpcodeRows} {bad : UInt64}
    (tags : table.map Prod.fst = Percolator.Core.rows.map Prod.fst)
    (each : ∀ (op : UInt8) (run : EntryPoint), (op, run) ∈ table →
      ∃ reference : EntryPoint, (op, reference) ∈ Percolator.Core.rows ∧ RowAgrees op run reference) :
    AgreesOnBooks (CheckedDispatch.dispatchRows table bad) := by
  intro dep a ms sg ix cpi linked returns post books policy bounds unlinked ok accepted
  have unique : (table.map Prod.fst).Nodup := by
    rw [tags]
    decide
  let st := LeanSVM.Verify.Handler.start a ms sg ix dep.progId cpi linked returns
  have same : st.mem = (serializeTx a ms sg ix dep.progId).mem := rfl
  obtain ⟨long, run, member, ran⟩ := dispatchRows_row bounds same ok unique
  obtain ⟨reference, target, row⟩ := each (byteArrayRead ix 0) run member
  obtain ⟨other, done, calls, final, committed⟩ :=
    row dep a ms sg ix cpi linked returns post books policy bounds unlinked long rfl ran accepted
  have route : Percolator.Core.program ACC_MEM_LO st = reference ACC_MEM_LO st :=
    Percolator.Core.routes target a ms sg ix dep.progId st bounds same long rfl
  exact ⟨other, route.trans done, calls, final, committed⟩

#print axioms Rootbit.CoreHistory.matchesOfAgrees
#print axioms Rootbit.CoreHistory.agreesOfRows

/-! The three running totals of NoRug count the same accepted entries.
The withdrawal clause is different: it quantifies over Attempts, including
signer lists that do not have to occur in the deployment history. -/
namespace RugStep
open Percolator.Core.Audit.NoRugText
open Percolator.Core.Audit.Headline (sided)

theorem mapTallied (h : MatchesOnBooks p) {dep : Deployment} (installed : dep.entrypoint = p)
    {keep : Chain → Chain → Prop} {f : Chain → Chain → Nat} {a c : Chain} {n : Nat}
    (path : Tallied dep keep f a n c) (start : Reached Percolator.Core.program (referenceDep dep) a) :
    Tallied (referenceDep dep) keep f a n c := by
  induction path with
  | done t => exact .done t
  | entry one kept _ ih =>
    have step := prefixStep h installed start one
    exact .entry step kept (ih (advance start (.entry step (.nil _))))
  | between time _ ih =>
    have path := replayPrefix h installed time start
    exact .between path (ih (advance start path))

def LockFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (dex k owner : Pubkey) (floor : Nat) (c c' : Chain) (gone : Nat),
    Reached entry dep c → MarketOf c dep.progId dex k → PortfolioOf c dep.progId dex owner →
    (∃ l ∈ sided c owner, l.market = k ∧ floor ≤ l.cachedMm.toNat) →
    Tallied dep (NotSmaller dep.progId dex k owner floor) (fun a b => lockLoss a b k owner) c gone c' →
    min (lockIn c k owner) floor ≤ lockIn c' k owner + gone

def GainsFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (ps : List Pubkey) (c c' : Chain) (gone : Nat),
    Reached entry dep c → MarketOf c dep.progId dex k → (marketAt c k).status ≠ STATUS_RESOLVED →
    ps.Nodup → (∀ owner ∈ ps, PortfolioOf c dep.progId dex owner) →
    Tallied dep (StillLive dep.progId dex k ps) (fun a b => (ps.map fun owner =>
      paid a b k owner + lost a b k owner).sum) c gone c' →
    backed c k ps ≤ backed c' k ps + gone

def BufferFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (floor : Nat) (c c' : Chain) (gone : Nat),
    Reached entry dep c → MarketOf c dep.progId dex k → (marketAt c k).status ≠ STATUS_RESOLVED →
    floor ≤ bankruptcyBufferAsks (marketAt c k) →
    Tallied dep (AsksAtLeast dep.progId dex k floor) (paidForBroke k) c gone c' →
    min (marketAt c k).bankruptcyBuffer.toNat floor ≤ (marketAt c' k).bankruptcyBuffer.toNat + gone

abbrev Withdrawal (entry : EntryPoint) :=
  Attempt entry IxOp.withdrawCollateral Percolator.Core.Impl.Withdraw.Withdraw.count

def pflKey (d : Withdrawal p) : Pubkey :=
  (d.account Percolator.Core.Impl.Withdraw.Withdraw.pfl Rec.Portfolio.readBytes).key

def MarginPaid (c : Chain) (k : Pubkey) : Prop :=
  let held := Rec.Portfolio.readBytes (c.acctOrEmpty k).data
  TradeText.initialMargins c k ≤ held.capital.toNat + held.totalLockedMm.toNat

def MarginFor (entry : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (d : Withdrawal entry),
    Reached entry dep d.c → d.pid = dep.progId → d.ok → MarginPaid d.after (pflKey d)

def NoRugFor (entry : EntryPoint) : Prop :=
  LockFor entry ∧ MarginFor entry ∧ GainsFor entry ∧ BufferFor entry

set_option maxHeartbeats 1200000 in
example : NoRugFor Percolator.Core.program = NoRugText.NoRug := rfl

/-- Change just the code. Keep the actual instruction, account list,
signers and calls to other programs, including their return handlers. -/
def asCore (d : Withdrawal p) : Percolator.Core.Audit.Withdraw.Call :=
  ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, d.enough, d.fits,
   d.opcode, d.policy, d.unlinked⟩

theorem afterRun {op : UInt8} {n : Nat} (d : Attempt p op n) {post : SvmState}
    (run : p ACC_MEM_LO d.start = .ok () post) (accepted : EndAccepted d.c d.metas d.sg d.pid post) :
    d.after = removeEmptied d.c (commitIx d.c d.metas d.sg post) := by
  simp only [Attempt.after, Attempt.committed, d.result_of_run run accepted]

set_option maxHeartbeats 1200000 in
theorem sameWithdrawal (h : AgreesOnBooks p) {dep : Deployment} {d : Withdrawal p}
    (books : Books dep d.c) (pid : d.pid = dep.progId) (ok : d.ok) :
    (asCore d).ok ∧ (asCore d).after = d.after := by
  obtain ⟨post, run, accepted⟩ := ok
  have step := h dep d.c d.metas d.sg d.ix d.cpi d.linked d.returns post books
  rw [← pid] at step
  obtain ⟨other, ran, _, valid, same⟩ := step d.policy d.fits d.unlinked run accepted
  refine ⟨⟨other, ran, valid⟩, ?_⟩
  exact (afterRun (asCore d) (post := other) ran valid).trans
    ((congrArg (removeEmptied d.c) same).trans (afterRun d run accepted).symm)

set_option maxHeartbeats 1200000 in
theorem noRugOnBooks (h : AgreesOnBooks p) : NoRugFor p := by
  have reference : NoRugText.NoRug := Percolator.Core.Proofs.NoRug.noRug
  have sim := matchesOfAgrees h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dep dex k owner floor c last gone r market portfolio minimum path
    have start := reachedOnBooks sim r
    exact reference.1 (referenceDep dep) dex k owner floor c last gone start market portfolio minimum
      (mapTallied sim r.1 path start)
  · intro dep d r pid ok
    obtain ⟨accepted, same⟩ := sameWithdrawal h (booksReached sim r) pid ok
    have margin : MarginPaid (asCore d).after (pflKey d) :=
      reference.2.1 (referenceDep dep) (asCore d) (reachedOnBooks sim r) pid accepted
    exact (congrArg (fun c => MarginPaid c (pflKey d)) same).mp margin
  · intro dep dex k ps c last gone r market live unique portfolios path
    have start := reachedOnBooks sim r
    exact reference.2.2.1 (referenceDep dep) dex k ps c last gone start market live unique portfolios
      (mapTallied sim r.1 path start)
  · intro dep dex k floor c last gone r market live minimum path
    have start := reachedOnBooks sim r
    exact reference.2.2.2 (referenceDep dep) dex k floor c last gone start market live minimum
      (mapTallied sim r.1 path start)

#print axioms Rootbit.CoreHistory.RugStep.mapTallied
#print axioms Rootbit.CoreHistory.RugStep.sameWithdrawal
#print axioms Rootbit.CoreHistory.RugStep.noRugOnBooks
end RugStep

/-! Transport the seven Exit promises. Forward replay supplies the reference
starting chain. Going back, use the audit's successful attempts, including
their exact inputs. The types of Unsigned and Leave mention Core.program
directly, so a proof about those types alone would not give a port witness. -/
namespace ExitStep

open Percolator.Core.Audit.Exit Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Never (vaultOf)

/-- Change only the program. In particular do not choose a different CPI
handler, set of signers, instruction, account list, or return-data handler. -/
def rerun (run : EntryPoint) {op : UInt8} {n : Nat}
    (d : Attempt Percolator.Core.program op n) : Attempt run op n :=
  ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, d.enough,
   d.fits, d.opcode, d.policy, d.unlinked⟩

inductive Silent (run : EntryPoint) (pid : Pubkey) : Chain → Nat → Chain → Prop where
  | done (c : Chain) : Silent run pid c 0 c
  | step {op : UInt8} {n : Nat} {c' : Chain} (d : Attempt run op 0)
      (mine : d.pid = pid) (nobody : d.sg = []) (ok : d.ok)
      (rest : Silent run pid d.after n c') : Silent run pid d.c (n + 1) c'

/-- The descriptor d supplies keys and the resolved amount from its *input*.
Only the new program supplies the success and the next chain. -/
inductive Paid (run : EntryPoint) (pid dex : Pubkey) : Chain → Leavers → Chain → Prop where
  | done (c : Chain) : Paid run pid dex c [] c
  | step {p to : Pubkey} {rest : Leavers} {c' : Chain} (d : Percolator.Core.Audit.Withdraw.Call)
      (mine : d.pid = pid) (here : d.dex.key = dex) (whose : d.pfl.key = p)
      (into : d.dest.key = to) (signs : d.sg = [(portfolioAt d.c p).owner])
      (all : d.amount = (portfolioAt d.c p).capital) (ok : (rerun run d).ok)
      (more : Paid run pid dex (rerun run d).after rest c') :
      Paid run pid dex d.c ((p, to) :: rest) c'

/-- A cut before an unsigned action. The second segment starts by advancing
the original slot after the first segment. No future success is a premise. -/
inductive Ready (dep : Deployment) : Chain → Prop where
  | initial {c : Chain} (seen : Reached Percolator.Core.program (referenceDep dep) c) : Ready dep c
  | later {c c₀ : Chain} {n : Nat} {t : UInt64}
      (seen : Reached Percolator.Core.program (referenceDep dep) c)
      (first : Unsigned dep.progId c n c₀) (le : c.slot ≤ t) : Ready dep { c₀ with slot := t }
  | next {op : UInt8} (d : Attempt Percolator.Core.program op 0)
      (before : Ready dep d.c) (mine : d.pid = dep.progId) (none : d.sg = [])
      (ok : d.ok) : Ready dep d.after

/-- The choices already made by preceding owners, including repeated
destinations. No unsigned call is interleaved with their payments. -/
inductive Paying (dep : Deployment) : Chain → Prop where
  | start {c : Chain} (ready : Ready dep c) : Paying dep c
  | next (d : Percolator.Core.Audit.Withdraw.Call) (before : Paying dep d.c) (mine : d.pid = dep.progId)
      (signs : d.sg = [(portfolioAt d.c d.pfl.key).owner])
      (all : d.amount = (portfolioAt d.c d.pfl.key).capital) (ok : d.ok) : Paying dep d.after

def SameAfter (run : EntryPoint) {op : UInt8} {n : Nat}
    (d : Attempt Percolator.Core.program op n) : Prop :=
  (rerun run d).ok ∧ (rerun run d).after = d.after

/-- Local reverse obligations. Unsigned itself does not constrain the opcode.
An owner close observes the committed state before Solana removes the account. -/
structure Back (run : EntryPoint) : Prop where
  unsigned : ∀ (dep : Deployment) {op : UInt8} (d : Attempt Percolator.Core.program op 0),
    dep.entrypoint = run → Ready dep d.c → d.pid = dep.progId → d.sg = [] → d.ok → SameAfter run d
  debit : ∀ (dep : Deployment) (d : Percolator.Core.Audit.Withdraw.Call),
    dep.entrypoint = run → Paying dep d.c → d.pid = dep.progId →
    d.sg = [(portfolioAt d.c d.pfl.key).owner] →
    d.amount = (portfolioAt d.c d.pfl.key).capital → d.ok → SameAfter run d
  sweep : ∀ (dep : Deployment) (w : Percolator.Core.Audit.Withdraw.Call) (owner : Pubkey),
    dep.entrypoint = run → Reached Percolator.Core.program (referenceDep dep) w.c →
    w.pid = dep.progId → w.sg = [owner] →
    w.ix = ⟨⟨IxOp.withdrawCollateral :: u64ToLeBytes Impl.Withdraw.ALL⟩⟩ →
    w.ok → SameAfter run w
  close : ∀ (dep : Deployment) (w : Percolator.Core.Audit.Withdraw.Call) (x : Percolator.Core.Audit.OwnerOps.ClosePfl) (owner : Pubkey),
    dep.entrypoint = run → Reached Percolator.Core.program (referenceDep dep) w.c →
    w.pid = dep.progId → w.sg = [owner] →
    w.ix = ⟨⟨IxOp.withdrawCollateral :: u64ToLeBytes Impl.Withdraw.ALL⟩⟩ → w.ok →
    x.c = w.after → x.pid = dep.progId → x.sg = [owner] → x.ok →
    SameAfter run x ∧ (rerun run x).committed = x.committed

theorem release {dep : Deployment} {a b : Chain} {n : Nat} (back : Back p)
    (installed : dep.entrypoint = p) (path : Unsigned dep.progId a n b)
    (ready : Ready dep a) : Silent p dep.progId a n b ∧ Ready dep b := by
  induction path with
  | done c => exact ⟨.done c, ready⟩
  | step d mine nobody ok _ ih =>
    obtain ⟨accept, same⟩ := back.unsigned dep d installed ready mine nobody ok
    obtain ⟨tail, last⟩ := ih (.next d ready mine nobody ok)
    refine ⟨.step (rerun p d) mine nobody accept ?_, last⟩
    rw [same]
    exact tail

theorem pay {dep : Deployment} {dex : Pubkey} {a b : Chain} {xs : Leavers} (back : Back p)
    (installed : dep.entrypoint = p) (path : Leave dep.progId dex a xs b)
    (ready : Paying dep a) : Paid p dep.progId dex a xs b := by
  induction path with
  | done c => exact .done c
  | step d mine here whose into signs all ok _ ih =>
    have sig : d.sg = [(portfolioAt d.c d.pfl.key).owner] := by
      rw [whose]
      exact signs
    have amt : d.amount = (portfolioAt d.c d.pfl.key).capital := by
      rw [whose]
      exact all
    obtain ⟨accept, same⟩ := back.debit dep d installed ready mine sig amt ok
    refine .step d mine here whose into signs all accept ?_
    rw [same]
    exact ih (.next d ready mine sig amt ok)

def closed (run : EntryPoint) (x : Percolator.Core.Audit.OwnerOps.ClosePfl) : Prop :=
  let a := (rerun run x).committed.acctOrEmpty x.pfl.key
  a.lamports = 0 ∧ a.data.size = 0 ∧ a.owner = systemProgId

def DeadMarketFor (run : EntryPoint) (dep : Deployment) (c : Chain) (dex mkt : Pubkey) : Prop :=
  Reached run dep c ∧ DexOf c dep.progId dex ∧
  OnlyItSigns dep (dexAt c dex).vaultPda ∧ tokens c (dexAt c dex).vaultPda < most ∧
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧ MarketOf c dep.progId dex mkt ∧
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))

example : DeadMarketFor Percolator.Core.program =
    Percolator.Core.Audit.Exit.DeadMarket := rfl

def AllOverFor (run : EntryPoint) (dep : Deployment) (c : Chain) (dex : Pubkey) (markets : List Pubkey) : Prop :=
  markets.Nodup ∧ ∀ m ∈ markets, DeadMarketFor run dep c dex m ∨
    (MarketOf c dep.progId dex m ∧ (marketAt c m).status = STATUS_RESOLVED)

example : AllOverFor Percolator.Core.program =
    Percolator.Core.Audit.Exit.AllOver := rfl

def NobodyStuckEverFor (run : EntryPoint)
    (quiet : Pubkey → Chain → Nat → Chain → Prop) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (later : UInt64),
  DeadMarketFor run dep c dex mkt → Holders c dep.progId dex mkt holders →
  c.slot ≤ later → (c.slot < later ∨ WoundDownBefore c mkt) →
  (∀ p ∈ holders, OthersAreYoung { c with slot := later } mkt p) →
  ∃ first calls c₀ c', first ≤ 1 ∧ first + calls ≤ 2 + 3 * holders.length ∧ quiet dep.progId c first c₀ ∧
    quiet dep.progId { c₀ with slot := later } calls c' ∧ Released c' dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c' mkt holders (lockAtRisk c))

example : NobodyStuckEverFor Percolator.Core.program Unsigned =
    Percolator.Core.Audit.Exit.NobodyStuckEver := rfl

def OwnExitEverFor (run : EntryPoint)
    (quiet : Pubkey → Chain → Nat → Chain → Prop) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex mkt p : Pubkey),
  DeadMarketFor run dep c dex mkt → PortfolioOf c dep.progId dex p → OthersAreYoung c mkt p →
  ∃ calls c', calls ≤ 3 ∧ quiet dep.progId c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

example : OwnExitEverFor Percolator.Core.program Unsigned =
    Percolator.Core.Audit.Exit.OwnExitEver := rfl

def MarketOpensAgainFor (run : EntryPoint)
    (quiet : Pubkey → Chain → Nat → Chain → Prop) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  Reached run dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt → NoContracts (marketAt c mkt) → Young c (marketAt c mkt) →
  UnitHolders c dep.progId dex mkt holders → (∀ p ∈ holders, OthersAreYoung c mkt p) →
  ∃ calls c', calls ≤ 2 * holders.length ∧ quiet dep.progId c calls c' ∧
    (Reopened c' mkt ∨ WindsDown c' mkt) ∧
    ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p

example : MarketOpensAgainFor Percolator.Core.program Unsigned =
    Percolator.Core.Audit.Exit.MarketOpensAgain := rfl

def EverybodyCanLeaveFor (run : EntryPoint)
    (payout : Pubkey → Pubkey → Chain → Leavers → Chain → Prop) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (leavers : Leavers),
  Reached run dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  TokenInOrder c dex → (leavers.map (·.1)).Nodup →
  (∀ l ∈ leavers, PortfolioOf c dep.progId dex l.1 ∧ NoOpenPosition c l.1) →
  (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧ tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
  ∃ c', payout dep.progId dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
    (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
    tokens c' (vaultOf c dex) + (leavers.map fun l => free c l.1).sum = tokens c (vaultOf c dex) ∧
    (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with
        capital := 0, bankrupt := if free c l.1 = 0 then (portfolioAt c l.1).bankrupt else 0 }) ∧
    ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vaultOf c dex →
      c'.acctOrEmpty k = c.acctOrEmpty k

example : EverybodyCanLeaveFor Percolator.Core.program Leave =
    Percolator.Core.Audit.Exit.EverybodyCanLeave := rfl

def AlwaysCanCloseFor (run : EntryPoint) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex p to : Pubkey),
  Reached run dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  TokenInOrder c dex → PortfolioOf c dep.progId dex p → positions c p = [] → CanReceive c dex p to →
  let owner := (portfolioAt c p).owner
  tokens c to + free c p < 2 ^ 64 →
  Fits ((c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty p).lamports.toNat) →
  ∃ (w : Percolator.Core.Audit.Withdraw.Call) (x : OwnerOps.ClosePfl),
    w.c = c ∧ w.pid = dep.progId ∧ w.sg = [owner] ∧
    w.ix = ⟨⟨IxOp.withdrawCollateral :: u64ToLeBytes Impl.Withdraw.ALL⟩⟩ ∧
    w.metas = [⟨dex, false⟩, ⟨p, true⟩, ⟨owner, false⟩, ⟨to, true⟩, ⟨(dexAt c dex).quoteMint, false⟩,
      ⟨vaultOf c dex, true⟩, ⟨splTokenProgId, false⟩] ∧
    x.c = (rerun run w).after ∧ x.pid = dep.progId ∧ x.sg = [owner] ∧ x.ix = ⟨⟨[IxOp.closeAccount]⟩⟩ ∧
    x.metas = [⟨p, true⟩, ⟨owner, true⟩] ∧
    (rerun run w).ok ∧ (rerun run x).ok ∧ closed run x ∧ tokens (rerun run x).after to = tokens c to + free c p ∧
    ((rerun run x).after.acctOrEmpty owner).lamports.toNat =
      (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty p).lamports.toNat

example : AlwaysCanCloseFor Percolator.Core.program =
    Percolator.Core.Audit.Exit.AlwaysCanClose := rfl

def EverybodyLeavesADeadMarketFor (run : EntryPoint)
    (quiet : Pubkey → Chain → Nat → Chain → Prop)
    (payout : Pubkey → Pubkey → Chain → Leavers → Chain → Prop) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (into : Pubkey → Pubkey) (later : UInt64),
  DeadMarketFor run dep c dex mkt → Holders c dep.progId dex mkt holders →
  c.slot ≤ later → (c.slot < later ∨ WoundDownBefore c mkt) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) →
  TokenInOrder c dex → (∀ p ∈ holders, CanReceive c dex p (into p) ∧
    tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) →
  let leavers := holders.map fun p => (p, into p)
  ∃ first calls c₀ c₁ c', first ≤ 1 ∧ first + calls ≤ 2 + 3 * holders.length ∧ quiet dep.progId c first c₀ ∧
    quiet dep.progId { c₀ with slot := later } calls c₁ ∧ Released c₁ dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c₁ mkt holders fun _ => 0) ∧
    payout dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = later ∧
    ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧ free c₁ p = Headline.money c₁ p ∧
      tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p)

example : EverybodyLeavesADeadMarketFor Percolator.Core.program Unsigned Leave =
    Percolator.Core.Audit.Exit.EverybodyLeavesADeadMarket := rfl

def EverybodyLeavesTheDexFor (run : EntryPoint)
    (quiet : Pubkey → Chain → Nat → Chain → Prop)
    (payout : Pubkey → Pubkey → Chain → Leavers → Chain → Prop) : Prop :=
  ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (markets holders : List Pubkey)
    (into : Pubkey → Pubkey) (later : UInt64),
  Reached run dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  tokens c (vaultOf c dex) < most → TokenInOrder c dex →
  AllOverFor run dep c dex markets → AllHolders c dep.progId dex markets holders →
  (∀ p ∈ holders, CanReceive c dex p (into p) ∧
    tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) →
  c.slot ≤ later →
  (c.slot < later ∨ ∀ m ∈ markets, (marketAt c m).status = STATUS_RESOLVED ∨ WoundDownBefore c m) →
  let leavers := holders.map fun p => (p, into p)
  ∃ first calls c₀ c₁ c', first ≤ markets.length ∧ first + calls ≤ 2 * markets.length + 18 * holders.length ∧
    quiet dep.progId c first c₀ ∧ quiet dep.progId { c₀ with slot := later } calls c₁ ∧
    (∀ m ∈ markets, Released c₁ dep.progId dex m) ∧
    ((∀ m ∈ markets, NoGainCut c m holders) →
      (∀ m ∈ markets, (marketAt c m).status ≠ STATUS_RESOLVED →
        (marketAt c₁ m).resolvedDen.toNat = owedThen c m holders ∧
        min (marketAt c m).realizedPool.toNat (owedThen c m holders) ≤ (marketAt c₁ m).resolvedNum.toNat) ∧
      ∀ p ∈ holders, Headline.money c p + gainsPaid c c₁ markets p ≤ Headline.money c₁ p + lossNow c p) ∧
    payout dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = later ∧
    ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧ free c₁ p = Headline.money c₁ p ∧
      tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p)

example : EverybodyLeavesTheDexFor Percolator.Core.program Unsigned Leave =
    Percolator.Core.Audit.Exit.EverybodyLeavesTheDex := rfl

theorem referenceDead (h : MatchesOnBooks p) {dep : Deployment} {c : Chain} {dex mkt : Pubkey}
    (dead : DeadMarketFor p dep c dex mkt) : DeadMarket (referenceDep dep) c dex mkt :=
  ⟨reachedOnBooks h dead.1, dead.2⟩

theorem ownExit (h : MatchesOnBooks p) (back : Back p) :
    OwnExitEverFor p (Silent p) := by
  have audit : OwnExitEver := Percolator.Core.Proofs.MarketEach.ownExitEver
  intro dep c dex mkt who dead mine young
  have start := referenceDead h dead
  obtain ⟨n, last, small, path, facts⟩ := audit (referenceDep dep) c dex mkt who start mine young
  exact ⟨n, last, small, (release (dep := dep) back dead.1.1 path (.initial start.1)).1, facts⟩

theorem reopens (h : MatchesOnBooks p) (back : Back p) :
    MarketOpensAgainFor p (Silent p) := by
  have audit : MarketOpensAgain := Percolator.Core.Proofs.DeadSideEnds.marketOpensAgain
  intro dep c dex mkt holders seen there _ only few sizes isMarket empty young all others
  have start := reachedOnBooks h seen
  obtain ⟨n, last, small, path, facts⟩ :=
    audit (referenceDep dep) c dex mkt holders start there only few sizes isMarket empty young all others
  exact ⟨n, last, small, (release (dep := dep) back seen.1 path (.initial start)).1, facts⟩

theorem nobodyStuck (h : MatchesOnBooks p) (back : Back p) :
    NobodyStuckEverFor p (Silent p) := by
  have audit : NobodyStuckEver := Percolator.Core.Proofs.MarketEach.nobodyStuckEver
  intro dep c dex mkt holders later dead all le gap young
  have start := referenceDead h dead
  obtain ⟨first, calls, mid, last, one, small, a, b, facts⟩ :=
    audit (referenceDep dep) c dex mkt holders later start all le gap young
  have left := release (dep := dep) back dead.1.1 a (.initial start.1)
  have right := release (dep := dep) back dead.1.1 b (.later start.1 a le)
  exact ⟨first, calls, mid, last, one, small, left.1, right.1, facts⟩

theorem everybodyCanLeave (h : MatchesOnBooks p) (back : Back p) :
    EverybodyCanLeaveFor p (Paid p) := by
  have audit : EverybodyCanLeave := Percolator.Core.Proofs.EverybodyOut.everybodyCanLeave
  intro dep c dex leavers seen isDex only order nodup flat room
  have start := reachedOnBooks h seen
  obtain ⟨last, route, facts⟩ :=
    audit (referenceDep dep) c dex leavers start isDex only order nodup flat room
  exact ⟨last, pay (dep := dep) back seen.1 route (.start (.initial start)), facts⟩

theorem everybodyLeavesMarket (h : MatchesOnBooks p) (back : Back p) :
    EverybodyLeavesADeadMarketFor p (Silent p) (Paid p) := by
  have audit : EverybodyLeavesADeadMarket := Percolator.Core.Proofs.EverybodyOut.everybodyLeavesADeadMarket
  intro dep c dex mkt holders into later dead all le gap here order can _
  have start := referenceDead h dead
  obtain ⟨first, calls, mid, ready, last, one, small, a, b, gone, paid, route, facts⟩ :=
    audit (referenceDep dep) c dex mkt holders into later start all le gap here order can
  have left := release (dep := dep) back dead.1.1 a (.initial start.1)
  have right := release (dep := dep) back dead.1.1 b (.later start.1 a le)
  exact ⟨first, calls, mid, ready, last, one, small, left.1, right.1, gone, paid,
         pay (dep := dep) back dead.1.1 route (.start right.2), facts⟩

theorem everybodyLeavesDex (h : MatchesOnBooks p) (back : Back p) :
    EverybodyLeavesTheDexFor p (Silent p) (Paid p) := by
  have audit : EverybodyLeavesTheDex := Percolator.Core.Proofs.EverybodyOutDex.everybodyLeavesTheDex
  intro dep c dex markets holders into later seen isDex only few order over all can le gap _
  have start := reachedOnBooks h seen
  have over' : AllOver (referenceDep dep) c dex markets :=
    ⟨over.1, fun m member => (over.2 m member).imp (referenceDead h) id⟩
  obtain ⟨first, calls, mid, ready, last, one, small, a, b, gone, paid, route, facts⟩ :=
    audit (referenceDep dep) c dex markets holders into later start isDex only few order over' all can le gap
  have left := release (dep := dep) back seen.1 a (.initial start)
  have right := release (dep := dep) back seen.1 b (.later start a le)
  exact ⟨first, calls, mid, ready, last, one, small, left.1, right.1, gone, paid,
         pay (dep := dep) back seen.1 route (.start right.2), facts⟩

theorem alwaysCanClose (h : MatchesOnBooks p) (back : Back p) :
    AlwaysCanCloseFor p := by
  have audit : AlwaysCanClose := Percolator.Core.Proofs.EverybodyOut.alwaysCanClose
  intro dep c dex who to seen isDex only order mine empty can owner room fits
  have start := reachedOnBooks h seen
  obtain ⟨w, x, wc, wp, ws, wi, wm, xc, xp, xs, xi, xm, wok, xok, erased, sent, rent⟩ :=
    audit (referenceDep dep) c dex who to start isDex only order mine empty can room fits
  have atW : Reached Percolator.Core.program (referenceDep dep) w.c := wc.symm ▸ start
  obtain ⟨withdrawn, sameW⟩ := back.sweep dep w owner seen.1 atW wp ws wi wok
  obtain ⟨⟨retired, sameX⟩, commit⟩ :=
    back.close dep w x owner seen.1 atW wp ws wi wok xc xp xs xok
  refine ⟨w, x, wc, wp, ws, wi, wm, xc.trans sameW.symm, xp, xs, xi, xm,
          withdrawn, retired, ?_, ?_, ?_⟩
  · unfold closed
    rw [commit]
    exact erased
  · rw [sameX]
    exact sent
  · rw [sameX]
    exact rent

#print axioms Rootbit.CoreHistory.ExitStep.ownExit
#print axioms Rootbit.CoreHistory.ExitStep.reopens
#print axioms Rootbit.CoreHistory.ExitStep.nobodyStuck
#print axioms Rootbit.CoreHistory.ExitStep.everybodyCanLeave
#print axioms Rootbit.CoreHistory.ExitStep.everybodyLeavesMarket
#print axioms Rootbit.CoreHistory.ExitStep.everybodyLeavesDex
#print axioms Rootbit.CoreHistory.ExitStep.alwaysCanClose

end ExitStep

#print axioms Rootbit.CoreHistory.reachedOnBooks
#print axioms Rootbit.CoreHistory.booksReached
#print axioms Rootbit.CoreHistory.staysSaneOnBooks
#print axioms Rootbit.CoreHistory.historyIff
#print axioms Rootbit.CoreHistory.reachedIff
#print axioms Rootbit.CoreHistory.countsAreExact
#print axioms Rootbit.CoreHistory.fundingUnderTheCap
end Rootbit.CoreHistory
