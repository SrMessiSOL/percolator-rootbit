import Percolator.Core.Audit.Never

/-! Conditional composition on Core's actual account definitions. The step
    premises below are obligations for an implementation, including a compiled
    one. No run of an implementation is taken as a proof of a premise. -/
set_option autoImplicit false
namespace Rootbit.VaultHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

private def amount {K : Type} (f : K → Nat) (xs : List K) := (xs.map f).sum

private theorem smaller {K : Type} (f : K → Nat) (xs ys : List K)
    (hd : xs.Nodup) (h : ∀ k ∈ xs, k ∈ ys) : amount f xs ≤ amount f ys := by
  induction xs generalizing ys with
  | nil => simp [amount]
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (h a (by simp))
    have sub : ∀ k ∈ xs, k ∈ l ++ r := by
      intro k hk
      have ne : k ≠ a := by
        intro eq
        subst k
        exact (List.nodup_cons.mp hd).1 hk
      simpa only [List.mem_append, List.mem_cons, ne, false_or] using h k (by simp [hk])
    have tail := ih (l ++ r) (List.nodup_cons.mp hd).2 sub
    simp only [amount, List.map_cons, List.map_append, List.sum_append, List.sum_cons] at tail ⊢
    omega

/-- Enlarge the touched set with any requested keys. Keys outside the touched
    set can lose money, so the inequality must point in this direction. -/
private theorem enlarge {K : Type} (f g : K → Nat) (v w : Nat) (mine xs : List K)
    (hd : mine.Nodup) (localBound : amount g mine + v ≤ amount f mine + w)
    (outside : ∀ k, k ∉ mine → g k ≤ f k) :
    ∃ ys : List K, ys.Nodup ∧ (∀ k ∈ mine, k ∈ ys) ∧ (∀ k ∈ xs, k ∈ ys) ∧
      amount g ys + v ≤ amount f ys + w := by
  classical
  induction xs with
  | nil => exact ⟨mine, hd, fun _ h => h, by simp, localBound⟩
  | cons a xs ih =>
    obtain ⟨ys, unique, touched, rest, bound⟩ := ih
    by_cases present : a ∈ ys
    · refine ⟨ys, unique, touched, ?_, bound⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact present
      · exact rest k h
    · refine ⟨a :: ys, List.nodup_cons.mpr ⟨present, unique⟩, ?_, ?_, ?_⟩
      · exact fun k h => List.mem_cons.mpr (.inr (touched k h))
      · intro k hk
        exact List.mem_cons.mpr ((List.mem_cons.mp hk).imp_right (rest k))
      · have ha := outside a (fun h => present (touched a h))
        simp only [amount, List.map_cons, List.sum_cons] at bound ⊢
        omega

/-- A permanent reserve may be carried in addition to every finite set of
    liabilities. Zero reserve specializes to Core's VaultCovers. -/
def Covered (pid dex vault : Pubkey) (reserve : Nat) (c : Chain) : Prop :=
  ∀ ks : List Pubkey, ks.Nodup → owedByAll c pid dex ks + reserve ≤ tokens c vault

def Follows (pid dex vault : Pubkey) (a b : Chain) : Prop :=
  ∃ mine : List Pubkey, mine.Nodup ∧
    owedByAll b pid dex mine + tokens a vault ≤ owedByAll a pid dex mine + tokens b vault ∧
    ∀ k, k ∉ mine → owedBy b pid dex k ≤ owedBy a pid dex k

theorem preserve {pid dex vault : Pubkey} {a b : Chain} {reserve : Nat}
    (initial : Covered pid dex vault reserve a) (step : Follows pid dex vault a b) :
    Covered pid dex vault reserve b := by
  intro ks distinct
  obtain ⟨mine, unique, bound, outside⟩ := step
  obtain ⟨ys, hy, _, sub, extended⟩ :=
    enlarge (owedBy a pid dex) (owedBy b pid dex) (tokens a vault) (tokens b vault)
      mine ks unique bound outside
  have part := smaller (owedBy b pid dex) ks ys distinct sub
  have full := initial ys hy
  unfold owedByAll at full ⊢
  unfold amount at part extended
  omega

/-- Use the old owner and pot authorities and count each account at most once. -/
def allowance (pid dex : Pubkey) (a b : Chain) (e : TxEntry) : Nat :=
  match e with
  | .ours metas sg _ _ => ((metas.map (·.key)).eraseDups.map (signedAway a b pid dex sg)).sum
  | _ => 0

structure LocalStep (pid dex vault : Pubkey) (a b : Chain) (e : TxEntry) : Prop where
  records : Follows pid dex vault a b
  signers : tokens a vault - tokens b vault ≤ allowance pid dex a b e

/-- Specialization checks that the two obligations are implied by the exact
    upstream one-step promises at the DEX's vault. Both are hypotheses. -/
theorem fromCore (records : RecordsFollowTheVault) (signers : VaultFallsOnlyForSigners)
    {dep : Deployment} {dex : Pubkey} {a b : Chain} {e : TxEntry}
    (step : Next dep dex a e b) (only : OnlyItSigns dep (vaultOf a dex)) :
    LocalStep dep.progId dex (vaultOf a dex) a b e := by
  refine ⟨records dep dex a b e step only, ?_⟩
  by_cases falls : tokens b (vaultOf a dex) < tokens a (vaultOf a dex)
  · obtain ⟨metas, sg, data, calls, rfl, bound⟩ := signers dep dex a b e step only falls
    exact bound
  · omega

/-- Keep gross withdrawals separate from inflows. A later deposit cannot
    retroactively authorize a withdrawal. A rollback leaves all three indices
    unchanged. The same DEX and vault are used at every step. -/
inductive History (pid dex vault : Pubkey) (start : Chain) : Chain → Nat → Nat → Prop
  | empty : History pid dex vault start start 0 0
  | abort {a : Chain} {paid signed : Nat} : History pid dex vault start a paid signed →
      History pid dex vault start a paid signed
  | commit {a b : Chain} {e : TxEntry} {paid signed : Nat} :
      History pid dex vault start a paid signed → LocalStep pid dex vault a b e →
      History pid dex vault start b (paid + (tokens a vault - tokens b vault))
        (signed + allowance pid dex a b e)

theorem allPrefixes {pid dex vault : Pubkey} {start last : Chain} {paid signed reserve : Nat}
    (initial : Covered pid dex vault reserve start)
    (steps : History pid dex vault start last paid signed) :
    Covered pid dex vault reserve last ∧ paid ≤ signed ∧ tokens start vault ≤ tokens last vault + paid := by
  induction steps with
  | empty => exact ⟨initial, Nat.le_refl _, by simp⟩
  | abort _ ih => exact ih
  | commit _ s ih =>
    obtain ⟨cover, gross, net⟩ := ih
    exact ⟨preserve cover s.records, Nat.add_le_add gross s.signers, by omega⟩

theorem vaultCovers {pid dex vault : Pubkey} {start last : Chain} {paid signed : Nat}
    (initial : VaultCovers start pid dex vault)
    (steps : History pid dex vault start last paid signed) :
    VaultCovers last pid dex vault ∧ paid ≤ signed := by
  have h := allPrefixes (reserve := 0) initial steps
  exact ⟨h.1, h.2.1⟩

#print axioms Rootbit.VaultHistory.fromCore
#print axioms Rootbit.VaultHistory.vaultCovers
end Rootbit.VaultHistory
