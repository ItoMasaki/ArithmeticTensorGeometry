import GeoJointEntropy

/-! A supporting affine bound for a log-sum with four equal terms
and two fixed terms. The Gibbs weights at the left endpoint give
a sufficient slope bound on the entire half-line. -/
noncomputable section
namespace ATG.Geo
open Real

private theorem rms_partition (s y : ℝ) :
    (∑ i : Fin 2, (2:ℝ) ^ (![2+s,1+y] i : ℝ)) =
      4 * (2:ℝ) ^ s + 2 * (2:ℝ) ^ y := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [rpow_add (by norm_num : (0:ℝ) < 2), rpow_add (by norm_num : (0:ℝ) < 2),
    rpow_one, rpow_two]
  norm_num

theorem rms_log_slope (x y c r : ℝ) (hr : 1/2 ≤ r)
    (hc : 2*c ≤ x * (4 * (2:ℝ) ^ (x / 2)) / (4 * (2:ℝ) ^ (x / 2) + 2 * (2:ℝ) ^ y)) :
    log (4 * (2:ℝ) ^ (x / 2) + 2 * (2:ℝ) ^ y) / log 2 - c ≤
      log (4 * (2:ℝ) ^ (x * r) + 2 * (2:ℝ) ^ y) / log 2 - 2*c*r := by
  let v : Fin 2 → ℝ := ![2+x/2,1+y]
  have h : 2*c ≤ x * gibbsBits v 0 := by
    rw [gibbsBits, show v 0 = 2 + x/2 from rfl, rms_partition (x/2) y,
      rpow_add (by norm_num : (0:ℝ) < 2), rpow_two, ← mul_div_assoc]
    norm_num
    exact hc
  have left := gibbs_bits_eq v
  have right := entropy_bits_le ![2+x*r,1+y] (gibbs_bits_mem v)
  rw [rms_partition (x/2) y, Fin.sum_univ_two] at left
  rw [rms_partition (x*r) y, Fin.sum_univ_two] at right
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at left right h
  linarith only [left, right, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr)]

theorem clifford_slope :
    2 * Real.sqrt (9^2+512^2) ≤ (1034:ℝ) * (4 * (2:ℝ) ^ ((1034:ℝ)/2)) /
      (4 * (2:ℝ) ^ ((1034:ℝ)/2) + 2 * (2:ℝ) ^ (0:ℝ)) := by
  have root : Real.sqrt (9^2+512^2) ≤ 513 :=
    (Real.sqrt_le_iff).mpr (by norm_num)
  have pow : (128:ℝ) ≤ (2:ℝ) ^ ((1034:ℝ)/2) := by
    calc
      (128:ℝ) = 2 ^ ((7:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_zero,le_div_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_right root
    (by positivity : 0 ≤ 4 * (2:ℝ) ^ ((1034:ℝ)/2) + 2 * 1)
  linarith only [pow,b]

#print axioms rms_log_slope
#print axioms clifford_slope
end ATG.Geo
