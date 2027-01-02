import Percolator.Core.Impl.TradeWithMatcher
import Std.Tactic.BVDecide

/- A local statement about the pure Scalar evaluator of the first pass.
   The workflow compares stockLookCalc to the unmodified upstream source and
   imports lookCalc from the patched checkout. No assumption on the market,
   position validity, capital, carried counts, credits or available cash. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Percolator.Core.Impl.TradeWithMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.TradeFill (Position pick)

@[inline] def stockLookCalc (capT capM qty slot counts credT credM : UInt64) (m : MarketAsk) (p q : Position) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  upToDate m q capM
  let stale := staleOf m slot
  let inT := pick (p.long ||| p.short ||| qty) 1 0
  let inM := pick (q.long ||| q.short ||| qty) 1 0
  let counts := counts ||| ((stale &&& inT) <<< 32) ||| ((stale &&& inM) <<< 33)
  if qty == 0 then
    upToDate m p capT
    let t ← creditOf m p.unpaid
    let k ← creditOf m q.unpaid
    return (counts, ← checkedAdd credT t, ← checkedAdd credM k)
  else return (counts, credT, credM)

private theorem bindOK {α β : Type} (x : α) (f : α → Except UInt64 β) :
    (Except.ok x >>= f) = f x := rfl

private theorem bindErr {α β : Type} (x : UInt64) (f : α → Except UInt64 β) :
    (Except.error x >>= f) = Except.error x := rfl

private theorem orZero (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  bv_decide

private theorem zeroMul (n d : UInt64) (hd : 0 < d.toNat) :
    (mulDivCeil 0 n d).eval = .ok 0 := by
  have hd' : (d.toNat - 1) / d.toNat = 0 := Nat.div_eq_of_lt (by omega)
  rw [mulDivCeil_eval_ok_iff]
  simp [hd, hd']

private theorem zeroMargin (t : Settle.Terms) (bps : UInt64) :
    (Settle.marginFor t 0 0 bps).eval = .ok 0 := by
  have h : (Settle.shareOfValue t.mark 0 bps).eval = .ok 0 := by
    rw [Settle.shareOfValue, Scalar.eval_bind, zeroMul _ _ (by decide)]
    exact zeroMul bps 10000 (by decide)
  rw [Settle.marginFor, Scalar.eval_bind, h]
  rfl

private theorem flatCurrent (m : MarketAsk) (f k unpaid cap : UInt64) :
    (upToDate m ⟨0, 0, f, k, unpaid, 0, 0, 0⟩ cap).eval = .ok () := by
  have add : (checkedAdd 0 0).eval = .ok 0 := by rfl
  have parts (s : Settle.Side) : (Settle.contractsOf s 0 f).eval = .ok 0 := by rfl
  unfold upToDate
  rw [Scalar.eval_bind, add]
  simp only [Scalar.eval_bind, parts, zeroMargin, bindOK]
  by_cases h : cap = 0
  · subst cap
    rfl
  · simp [Scalar.eval_require, Scalar.eval_pure, h, bindOK] <;> rfl

private theorem checkSide (m : MarketAsk) (p : Position) (cap : UInt64) :
    (Scalar.ite ((p.long ||| p.short ||| p.mm ||| p.im ||| p.lock) == 0)
      (Scalar.pure ()) (upToDate m p cap)).eval = (upToDate m p cap).eval := by
  rw [Scalar.eval_ite]
  split
  · rename_i h
    rcases p with ⟨a, b, f, k, c, d, e, g⟩
    simp only [beq_iff_eq, orZero] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    exact (flatCurrent m f k c cap).symm
  · rfl

/-- Every input gives the same three words on success or the same error. -/
theorem flatLookCalc_eq (capT capM qty slot counts credT credM : UInt64)
    (m : MarketAsk) (p q : Position) :
    (lookCalc capT capM qty slot counts credT credM m p q).eval =
    (stockLookCalc capT capM qty slot counts credT credM m p q).eval := by
  by_cases hqty : qty = 0
  · subst qty
    simp only [lookCalc, stockLookCalc, Scalar.eval_bind, checkSide,
      show ((0 : UInt64) == 0) = true from rfl, if_true]
    by_cases h : p.unpaid = q.unpaid
    · cases hc : (creditOf m q.unpaid).eval <;>
        simp only [Scalar.eval_ite, h, beq_self_eq_true, if_true, hc, bindOK, bindErr] <;> rfl
    · simp only [Scalar.eval_ite, beq_iff_eq, h, if_false]
  · simp only [lookCalc, stockLookCalc, Scalar.eval_bind, checkSide, beq_iff_eq, hqty, if_false]

#print axioms flatLookCalc_eq
end Percolator.Core.Impl.TradeWithMatcher
