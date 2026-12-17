import PrecisionRatePoint
import PrecisionRateZero

/-! Only the values on binary diagonals of a modular spectral point
are needed. These data give the exact zero-selector inequality and
hence the selector-free normalized comparison. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset Real

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (P : ModularPoint ι) {S : I → Finset ι} {w : I → ℝ} {δ : ℝ}

theorem logarithmic_bound (hp : 0 < δ)
    (law : ∀ i, P.Φ (ATG.Precision.diag (S i) 1) = (2:ℝ)^(w i / δ))
    {t x : I → ℕ} (rel : target S t ≤ supply S x 0) :
    demandCost w t ≤ sumPrice w x δ := by
  have two : 0 < (2:ℝ) := by norm_num
  have letter (i : I) (m : ℕ) :
      P.Φ (ATG.Precision.diag (S i) m) = (2:ℝ)^((m:ℝ)*w i/δ) := by
    rw [P.on_diag,law,mul_div_assoc,mul_comm (m:ℝ),rpow_mul_natCast two.le]
  have cmp := P.mono rel
  rw [P.on_target,P.on_supply] at cmp
  simp only [letter] at cmp
  rw [← rpow_sum_of_pos two,← sum_div] at cmp
  have lower := log_le_log (by positivity) cmp
  rw [log_rpow two] at lower
  rw [sumPrice,if_neg hp.ne',demandCost,← div_le_iff₀' hp,le_div_iff₀ (log_pos (by norm_num))]
  exact lower

theorem zero_selector (hp : 0 < δ)
    (law : ∀ i, P.Φ (ATG.Precision.diag (S i) 1) = (2:ℝ)^(w i / δ)) :
    ZeroSelectorBound S w (δ * bits (Fintype.card I)) :=
  fun _ _ rel => (P.logarithmic_bound hp law rel).trans (sumPrice_peak_bounds _ _ hp).2

theorem sparse (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (law : ∀ i, P.Φ (ATG.Precision.diag (S i) 1) = (2:ℝ)^(w i / δ)) :
    SparseTest S w δ :=
  (P.zero_selector hp law).sparse hw hp

#print axioms logarithmic_bound
#print axioms zero_selector
#print axioms sparse
end ATG.Precision.ModularPoint
