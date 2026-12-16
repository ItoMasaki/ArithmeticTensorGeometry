import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The relative loss when the two lighter balanced cuts are moved to
singleton cuts. Lean's convention for zero denominators gives factor
one when all four points coincide. -/
noncomputable section
namespace ATG.Geo
open Real

/-- Here b and c are the second and third balanced masses and C is
the largest sum of opposite distances. -/
def quadFactor (b c C : ℝ) : ℝ :=
  max (1 + 2*(b-c)/(C-2*(b-c))) (max (1 + 2*b/(C+2*c)) (1 + c/(2*b+c)))

variable {b c C : ℝ}

theorem quadFactor_one (hc : 0 ≤ c) (hb : c ≤ b) (C : ℝ) :
    1 ≤ quadFactor b c C := by
  have : 0 ≤ b := hc.trans hb
  exact le_max_of_le_right (le_max_of_le_right (le_add_of_nonneg_right (by positivity)))

private theorem loss (n d r : ℝ) (hd : 0 < d) (hr : 1 ≤ r)
    (cap : 1 + n/d ≤ r) : n ≤ (1 - r⁻¹)*(d+n) := by
  have pos : 0 < r := by linarith
  have h := (div_le_iff₀ hd).mp (show n/d ≤ r-1 by linarith)
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc r, mul_sub, mul_one, mul_inv_cancel₀ pos.ne']
  linarith

/-- Three constraints for the total deficit on the longest pair of
opposite edges and for the losses on the other four edges. -/
theorem quadFactor_losses (hc : 0 ≤ c) (hb : c ≤ b) (hC : 4*b ≤ C) :
    let p := 1 - (quadFactor b c C)⁻¹
    0 ≤ p ∧ 2*(b-c) ≤ p*C ∧ 2*b ≤ p*(C+2*(b+c)) ∧ c ≤ 2*p*(b+c) := by
  have one := quadFactor_one hc hb C
  have nn := sub_nonneg.mpr (inv_le_one_of_one_le₀ one)
  dsimp only
  refine ⟨nn, ?_⟩
  by_cases zero : b = 0
  · have : c = 0 := by linarith
    subst b c
    simp [quadFactor]
  have pos : 0 < b := lt_of_le_of_ne (hc.trans hb) (Ne.symm zero)
  have i := loss (2*(b-c)) (C-2*(b-c)) _ (by linarith) one (le_max_left _ _)
  have j := loss (2*b) (C+2*c) _ (by linarith) one
    (le_max_of_le_right (le_max_left _ _))
  have k := loss c (2*b+c) _ (by linarith) one (le_max_of_le_right (le_max_right _ _))
  exact ⟨by linarith only [i], by linarith only [j], by linarith only [k]⟩

/-- The Hilbert four-point inequality suffices even when all three
balanced masses are positive. -/
theorem quadFactor_le_sqrt_two (hc : 0 ≤ c) (hb : c ≤ b) (hC : 4*b ≤ C)
    (cross : C ≤ √2 * (C-2*(b-c))) : quadFactor b c C ≤ √2 := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have pos := Real.sqrt_nonneg 2
  have small : (4:ℝ)/3 ≤ √2 := by nlinarith
  by_cases zero : b = 0
  · have : c = 0 := by linarith
    subst b c
    simp [quadFactor]
  have bp : 0 < b := lt_of_le_of_ne (hc.trans hb) (Ne.symm zero)
  refine max_le ?_ (max_le ?_ ?_) <;> rw [add_comm, ← le_sub_iff_add_le]
  · apply (div_le_iff₀ (by linarith : 0 < C-2*(b-c))).mpr
    linarith
  · apply (div_le_iff₀ (by linarith : 0 < C+2*c)).mpr
    have h := mul_le_mul_of_nonneg_left (hC.trans cross) pos
    rw [← mul_assoc (√2) (√2), ← sq, hsq] at h
    apply le_of_mul_le_mul_left _ (by linarith : 0 < √2 + 1)
    rw [← mul_assoc (√2+1) (√2-1), ← sq_sub_sq, hsq]
    linarith
  · apply (div_le_iff₀ (by linarith : 0 < 2*b+c)).mpr
    nlinarith [mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ 2*b+c)]

/-- With one absent balanced cut the factor is just the ratio of
the largest and second largest opposite sums, provided the latter
is positive. -/
theorem quadFactor_of_zero (hb : 0 ≤ b) (hB : 0 < C-2*b) :
    quadFactor b 0 C = C/(C-2*b) := by
  have h : 0 < C := by linarith
  simp only [quadFactor, sub_zero, mul_zero, add_zero, zero_div]
  rw [max_eq_left (le_add_of_nonneg_right (by positivity : 0 ≤ 2*b/C)),
    max_eq_left (add_le_add_left (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*b) hB
      (by linarith : C-2*b ≤ C)) 1), eq_div_iff hB.ne', add_mul, div_mul_cancel₀ _ hB.ne']
  ring

#print axioms quadFactor_one
#print axioms quadFactor_losses
#print axioms quadFactor_le_sqrt_two
#print axioms quadFactor_of_zero
end ATG.Geo
