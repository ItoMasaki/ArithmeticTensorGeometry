import GeoAsymOptimal
import GeoAsymRms

/-! A grid-free certificate. Combine the weighted exponential bound
with Euler's quadrilateral inequality and the unit diameter bound. -/
noncomputable section
namespace ATG.Geo
open Finset Real ATG.Precision

private theorem mix_demand {t c z v u r : ℝ} (hz : 1 ≤ z) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (small : r * c ≤ t) (rms : v ≤ c * z) (cap : v ≤ u) :
    t - r * c - (1-r) * u ≤ z * t - v := by
  linarith only [mul_le_mul_of_nonneg_left rms hr.1,
    mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hr.2),
    mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hz)]

/-- Take r as large as the slope constraint allows. In particular r=1
is possible when the Euclidean demand norm is at most the reciprocal
root of the sum of the four inverse squared capacities. -/
theorem asym_rms_lower (d : Fin 4 → ℕ) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : ℕ) (hl : 8 ≤ l) (hd : ∀ i, l ≤ d i) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (small : r * sqrt (a^2+b^2) ≤ 1 / sqrt (invSquareSum d)) :
    (k:ℝ) + log ((l:ℝ)^2 * invSquareSum d) / log 2 +
      1 / sqrt (invSquareSum d) - r * sqrt (a^2+b^2) - (1-r) * (a+b) ≤
        asymOpt d k a b := by
  rw [← asym_bound_iff d k ha hb]
  intro P full
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with z|pos
  · simp [diagonalCost,cutDistance,Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total z.symm]
  let D := fun i j => cutDistance P i j / width P.w univ
  have unit (i j) : D i j ≤ 1 := (div_le_one pos).mpr (width_mono P.w P.nn (subset_univ _))
  have cap : a * D 0 2 + b * D 1 3 ≤ a + b :=
    add_le_add (mul_le_of_le_one_right ha (unit 0 2)) (mul_le_of_le_one_right hb (unit 1 3))
  have rms : a * D 0 2 + b * D 1 3 ≤ sqrt (a^2+b^2) * (2 * sideRms P) := by
    unfold D
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_left_comm,← mul_assoc 2]
    exact rms_diagonal_bound P full pos a b
  have mix := mix_demand (by linarith only [(normalized_sides P pos).2.2]) hr small rms cap
  rw [← mul_div_assoc,mul_one] at mix
  have sides : asymSides D = normalizedSides P := by
    funext i
    fin_cases i <;> rfl
  rw [asym_quote P pos,asymPrice,sides]
  apply mul_le_mul_of_nonneg_left _ pos.le
  unfold D at mix
  linarith only [mix,asym_rms_log P pos d l hl hd]

#print axioms asym_rms_lower
end ATG.Geo
