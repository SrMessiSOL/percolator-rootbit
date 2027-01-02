import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.HistoryOps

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
   fun dex => Percolator.Core.Proofs.Never.countsAreExact _ _ dex r,
   fun dex isDex => (Percolator.Core.Proofs.Never.staysSane _ _ dex r isDex).2⟩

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

theorem booksReached (h : MatchesOnBooks p) {dep : Deployment} {c : Chain}
    (r : Reached p dep c) : Books dep c := by
  obtain ⟨entry, ne, start, es, fresh, path⟩ := r
  have initial : Reached Percolator.Core.program (referenceDep dep) start :=
    ⟨rfl, ne, start, [], fresh, .nil _⟩
  exact booksOfPrefix (advance initial (replayPrefix h entry path initial))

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

#print axioms Rootbit.CoreHistory.booksReached
#print axioms Rootbit.CoreHistory.staysSaneOnBooks
#print axioms Rootbit.CoreHistory.historyIff
#print axioms Rootbit.CoreHistory.reachedIff
#print axioms Rootbit.CoreHistory.countsAreExact
#print axioms Rootbit.CoreHistory.fundingUnderTheCap
end Rootbit.CoreHistory
