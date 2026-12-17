import PrecisionBudget
import LiftFullCost

/-! Sharp additive losses for a finite supply menu. The real price pays
the log of the branch count at equal scores. Full-support comparisons
can spend only the integer part of this many bits. -/
noncomputable section
namespace ATG.Precision
open Finset Real ATG.Lift.Full

variable {I : Type} [Fintype I] [Nonempty I]

theorem sumPrice_peak_bounds (w : I → ℝ) (x : I → ℕ) {δ : ℝ} (hp : 0 < δ) :
    peakCost w x ≤ sumPrice w x δ ∧
      sumPrice w x δ ≤ peakCost w x + δ * bits (Fintype.card I) := by
  rw [sumPrice,if_neg hp.ne']
  constructor
  · refine sup'_le _ _ fun i hi => ?_
    have lp : 0 < log 2 := log_pos (by norm_num)
    have term : (2:ℝ) ^ ((x i:ℝ)*w i/δ) ≤ ∑ j, (2:ℝ)^((x j:ℝ)*w j/δ) :=
      single_le_sum (f := fun j => (2:ℝ)^((x j:ℝ)*w j/δ)) (fun _ _ => by positivity) hi
    have lower := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (log_le_log (by positivity) term) lp.le) hp.le
    rwa [log_rpow (by norm_num : (0:ℝ)<2),mul_div_cancel_right₀ _ lp.ne',
      mul_div_cancel₀ _ hp.ne'] at lower
  obtain ⟨i,h⟩ := supply_cost w x δ hp
  exact h.trans (add_le_add_right (le_sup' (fun j => (x j:ℝ)*w j) (mem_univ i)) _)

theorem sumPrice_peak_zero (w : I → ℝ) {δ : ℝ} (hp : 0 < δ) :
    sumPrice w (fun _ => 0) δ = peakCost w (fun _ => 0) + δ * bits (Fintype.card I) := by
  simp [sumPrice,hp.ne',peakCost,bits]

theorem sumPrice_peak_singleton (w : I → ℝ) (x : I → ℕ) {δ : ℝ} (hp : 0 < δ)
    (one : Fintype.card I = 1) : sumPrice w x δ = peakCost w x := by
  obtain ⟨lo,hi⟩ := sumPrice_peak_bounds w x hp
  exact le_antisymm (by simpa [one,bits] using hi) lo

/-- No smaller real-price overhead works for every capacity vector. -/
theorem sumPrice_overhead_iff (w : I → ℝ) {δ C : ℝ} (hp : 0 < δ) :
    (∀ x, sumPrice w x δ ≤ peakCost w x + C) ↔ δ * bits (Fintype.card I) ≤ C := by
  constructor
  · intro h
    have z := h (fun _ => 0)
    rw [sumPrice_peak_zero w hp] at z
    exact le_of_add_le_add_left z
  intro h x
  exact (sumPrice_peak_bounds w x hp).2.trans (add_le_add_left h _)

theorem branch_bits_bound {A : Type} [Fintype A] {t : A → ℕ} {x : I → ℕ} {k : ℕ}
    (rel : (∏ i, (2:ℕ)^t i) ≤ 2^k * ∑ i, 2^x i) :
    ∃ i, ∑ j, t j ≤ x i + Nat.log 2 (Fintype.card I) + k := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  refine ⟨i,?_⟩
  have bound : (∑ j, (2:ℕ) ^ x j) ≤ Fintype.card I * 2^x i := by
    simpa using (sum_le_sum (s := univ) (fun j hj =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (hi j hj)))
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card I)
  rw [prod_pow_eq_pow_sum] at rel
  have size := rel.trans_lt (Nat.mul_lt_mul_of_pos_left
    (bound.trans_lt (Nat.mul_lt_mul_of_pos_right lt (by positivity))) (by positivity))
  rw [← pow_add,← pow_add] at size
  by_contra! h
  exact not_le.mpr size (Nat.pow_le_pow_right (by decide) (by omega))

/-- For full supports, the zero-capacity menu already forces the optimal
overhead. The target can use one branch carrying the floor of log₂ |I|. -/
theorem full_peak_iff (ι I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] {δ C : ℝ} (hp : 0 < δ) :
    PeakTest (sites ι I) (fun _ => δ) δ C ↔ δ * (Nat.log 2 (Fintype.card I) : ℝ) ≤ C := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    let t (j : I) := if j = i then Nat.log 2 (Fintype.card I) else 0
    have ht : (∑ j, t j) = Nat.log 2 (Fintype.card I) := by simp [t]
    have rel : target (sites ι I) t ≤ supply (sites ι I) (fun _ => 0) 0 := by
      rw [ATG.Lift.Full.le_iff,prod_pow_eq_pow_sum,ht]
      simpa using Nat.pow_log_le_self 2 (Fintype.card_pos (α := I)).ne'
    have lower := h t _ _ rel
    rw [demandCost,← sum_mul,← Nat.cast_sum,ht,mul_comm] at lower
    simpa [peakCost] using lower
  intro h t x k rel
  obtain ⟨i,hi⟩ := branch_bits_bound (ATG.Lift.Full.le_iff.mp rel)
  have cap : (x i:ℝ) * δ ≤ peakCost (fun _ => δ) x :=
    le_sup' (fun j => (x j:ℝ)*δ) (mem_univ i)
  have cast := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp.le
  rw [demandCost,← sum_mul,← Nat.cast_sum]
  simp only [Nat.cast_add] at cast
  linarith only [cap,h,cast]

#print axioms branch_bits_bound
#print axioms sumPrice_peak_bounds
#print axioms sumPrice_peak_zero
#print axioms sumPrice_peak_singleton
#print axioms sumPrice_overhead_iff
#print axioms full_peak_iff
end ATG.Precision
