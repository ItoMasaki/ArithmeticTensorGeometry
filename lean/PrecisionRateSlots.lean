import PrecisionRateKraft
import PrecisionBudgetSharp

/-! The normalized capacities need only a bounded rounding allowance
beyond r times the logarithmic quote. For each long input word, first
store the branch payloads. The remaining slots on a full support encode
the names of the branches and the old selectors jointly. -/
noncomputable section
namespace ATG.Precision.Batching
open Finset Filter

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] in
private theorem payload_slots (w : I → ℝ) (x y : I → ℕ) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hl : 0 < L) (hy : ∀ i, L ≤ (y i:ℝ) * w i)
    {k m : ℕ} (a : Tag I k m) :
    ∃ u : I → ℕ, (∀ p, Fintype.card (Fiber a p) * x p ≤ u p * y p) ∧
      (↑(∑ p, u p) : ℝ)*L ≤
        (∑ p, (Fintype.card (Fiber a p) : ℝ) * (x p : ℝ) * w p) + Fintype.card I * L := by
  let c (p) := Fintype.card (Fiber a p) * x p
  let u (p) := c p / y p + 1
  refine ⟨u,fun p => ?_,?_⟩
  · have pos : 0 < y p := by
      by_contra! z
      have bad := hl.trans_le (hy p)
      rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,zero_mul] at bad
      exact (lt_irrefl _ bad)
    rw [mul_comm (u p)]
    exact (Nat.lt_mul_div_succ _ pos).le
  rw [Nat.cast_sum,sum_mul,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have room : (↑(c p / y p) : ℝ) * (y p:ℝ) ≤ (Fintype.card (Fiber a p) : ℝ) * (x p:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (c p) (y p)
  rw [show u p = c p / y p + 1 from rfl,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine add_le_add ?_ le_rfl
  apply (mul_le_mul_of_nonneg_left (hy p) (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right room (hw p).le

theorem rate_slots (w : I → ℝ) (x y : I → ℕ) (k r : ℕ)
    (hw : ∀ i, 0 < w i) {δ : ℝ} (hp : 0 < δ) (h : I) (hh : w h = δ)
    (hy : ∀ i, (r:ℝ)*(sumPrice w x δ + (k:ℝ)*δ) + 1 ≤ (y i:ℝ)*w i) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Tag I k (n*r),
      ∃ (u : I → ℕ) (q : ℕ), (∑ p, u p) + q + 1 ≤ n ∧
        (∀ p, Fintype.card (Fiber a p) * x p ≤ u p * y p) ∧
        (↑(n*r) : ℝ)*(sumPrice w x δ + (k:ℝ)*δ) ≤
          (∑ p, (Fintype.card (Fiber a p) : ℝ) * (x p : ℝ) * w p) + (↑(q*y h) : ℝ)*δ := by
  let P := sumPrice w x δ + (k:ℝ)*δ
  let L := (r:ℝ)*P + 1
  have le : peakCost w x ≤ P := (sumPrice_peak_bounds w x hp).1.trans
    (le_add_of_nonneg_right (by positivity))
  have nn := (peak_nonneg hw x).trans le
  have pos : 0 < L := by unfold L; positivity
  filter_upwards [eventually_ge_atTop ⌈((Fintype.card I:ℝ)+1)*L⌉₊] with n hn
  have slack : ((Fintype.card I:ℝ)+1)*L ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  intro a
  obtain ⟨u,room,cost⟩ := payload_slots w x y hw pos hy a
  let score := ∑ p, (Fintype.card (Fiber a p) : ℝ) * (x p : ℝ) * w p
  have bound : score ≤ ((n*r:ℕ):ℝ)*P := by
    unfold score
    rw [← fiber_score w x a]
    conv_rhs => rw [← nsmul_eq_mul,← Fintype.card_fin (n*r),← card_univ,← sum_const]
    exact sum_le_sum fun j _ => (cost_le_peak w x _).trans le
  have save : ((↑(∑ p, u p) : ℝ)+1)*L + ((n*r:ℕ):ℝ)*P ≤ (n:ℝ)*L + score := by
    rw [Nat.cast_mul]
    change _ ≤ score + _ at cost
    unfold L at *
    linarith only [slack,cost]
  have fit : (∑ p, u p) + 1 ≤ n := by
    have fit' : (↑(∑ p, u p) : ℝ)+1 ≤ (n:ℝ) :=
      le_of_mul_le_mul_right (by linarith only [save,bound]) pos
    exact_mod_cast fit'
  let q := n - ((∑ p, u p) + 1)
  have eq : (q:ℝ) = (n:ℝ) - ((↑(∑ p, u p) : ℝ)+1) := by
    unfold q
    rw [Nat.cast_sub fit,Nat.cast_add,Nat.cast_one]
  refine ⟨u,q,by unfold q; omega,room,?_⟩
  have tag := mul_le_mul_of_nonneg_left (hy h) (Nat.cast_nonneg q)
  rw [hh,← mul_assoc (q:ℝ)] at tag
  rw [Nat.cast_mul q]
  change ((n*r:ℕ):ℝ)*P ≤ score + _
  change (q:ℝ)*L ≤ _ at tag
  linarith only [save,tag,congrArg (fun z => z*L) eq]

#print axioms rate_slots
end ATG.Precision.Batching
