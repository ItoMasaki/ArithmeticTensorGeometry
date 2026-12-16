import PrecisionModel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! At positive scale a uniform additive shift in a menu price becomes
a shift of every branch exponent. Comparing the resulting exponential
sums allows branch-dependent corrections and convex interpolation. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset Real

variable {I : Type} [Fintype I]

/-- Exponential mass of branch prices with signed corrections. -/
def dualMass (δ : ℝ) (W D : I → ℝ) : ℝ :=
  ∑ i, (2 : ℝ) ^ ((W i + D i) / δ)

theorem dualMass_mono {δ : ℝ} (h : 0 < δ) {W V D F : I → ℝ}
    (le : ∀ i, W i + D i ≤ V i + F i) : dualMass δ W D ≤ dualMass δ V F :=
  sum_le_sum fun i _ => rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (div_le_div_of_nonneg_right (le i) h.le)

/-- Interpolating the corrections costs at most the corresponding
interpolation of the two endpoint masses. -/
theorem dualMass_convex (δ : ℝ) (W D F : I → ℝ) (z : ℝ) (hz : z ∈ Set.Icc 0 1) :
    dualMass δ W (fun i => z * D i + (1 - z) * F i) ≤
      z * dualMass δ W D + (1 - z) * dualMass δ W F := by
  unfold dualMass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have affine : log 2 * ((W i + (z * D i + (1 - z) * F i)) / δ) =
      z * (log 2 * ((W i + D i) / δ)) + (1 - z) * (log 2 * ((W i + F i) / δ)) := by ring
  rw [affine]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hz.1
    (sub_nonneg.mpr hz.2) (add_sub_cancel _ _)

variable [Nonempty I]

theorem dualMass_pos (δ : ℝ) (W D : I → ℝ) : 0 < dualMass δ W D :=
  sum_pos (fun _ _ => rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) univ_nonempty

/-- A constant correction to every branch translates the menu price. -/
theorem sumPrice_add_eq {δ : ℝ} (h : 0 < δ) (W : I → ℝ) (x : I → ℕ) (d : ℝ) :
    sumPrice W x δ + d = δ * (log (dualMass δ (fun i => (x i : ℝ) * W i)
      (fun _ => d)) / log 2) := by
  have two : (0 : ℝ) < 2 := by norm_num
  have pos : 0 < ∑ i, (2 : ℝ) ^ ((x i : ℝ) * W i / δ) :=
    sum_pos (fun _ _ => rpow_pos_of_pos two _) univ_nonempty
  rw [sumPrice, if_neg h.ne', dualMass]
  simp_rw [add_div, rpow_add two, ← sum_mul]
  rw [log_mul pos.ne' (rpow_pos_of_pos two _).ne', log_rpow two, add_div, mul_add,
    mul_div_cancel_right₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_div_cancel₀ _ h.ne']

/-- At positive scale the shifted price comparison is exactly a mass comparison. -/
theorem sumPrice_add_le_iff {δ : ℝ} (h : 0 < δ) (W V : I → ℝ) (x : I → ℕ) (d : ℝ) :
    sumPrice V x δ + d ≤ sumPrice W x δ ↔
      dualMass δ (fun i => (x i : ℝ) * V i) (fun _ => d) ≤
      dualMass δ (fun i => (x i : ℝ) * W i) (fun _ => 0) := by
  rw [sumPrice_add_eq h V x d, ← add_zero (sumPrice W x δ), sumPrice_add_eq h W x 0,
    mul_le_mul_iff_of_pos_left h, div_le_div_iff_of_pos_right (log_pos (by norm_num : (1 : ℝ) < 2)),
    log_le_log_iff (dualMass_pos _ _ _) (dualMass_pos _ _ _)]

#print axioms dualMass_mono
#print axioms dualMass_convex
#print axioms dualMass_pos
#print axioms sumPrice_add_eq
#print axioms sumPrice_add_le_iff
end ATG.Geo
