import GeoAsymEstimate

/-! A strictly positive margin for four distinct side capacities.
All numerical comparisons below are rational. -/
noncomputable section
namespace ATG.Geo
open Real Finset

theorem asym_example_lower : 8665/1000 < asymOpt ![1034,1037,1036,1035] 1 9 512 := by
  let d : Fin 4 → ℕ := ![1034,1037,1036,1035]
  have hd (i : Fin 4) : 1034 ≤ d i := by
    fin_cases i <;> norm_num [d,Matrix.cons_val]
  have S := invSquareSum_pos d (fun i => lt_of_lt_of_le (by norm_num) (hd i))
  have scale : 517749/1000 < 1 / sqrt (invSquareSum d) := by
    rw [one_div,← sqrt_inv]
    apply lt_sqrt_of_sq_lt
    simp only [invSquareSum,d,Fin.sum_univ_four,Matrix.cons_val]
    norm_num
  have demand : sqrt (9^2 + 512^2) < 5120791/10000 := by
    rw [sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have mass : 19955/10000 ≤ log ((1034:ℝ)^2 * invSquareSum d) / log 2 := by
    have base : 11/17 ≤ log 2 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (17/16)⁻¹)
      rw [log_inv] at h
      have power := log_le_log (by positivity) (by norm_num : ((17:ℝ)/16)^11 ≤ 2)
      rw [log_pow,Nat.cast_ofNat] at power
      norm_num at h
      linarith only [h,power]
    have ratio : (2:ℝ)^2 / (1034^2 * invSquareSum d) - 1 ≤ 29/10000 := by
      simp only [invSquareSum,d,Fin.sum_univ_four,Matrix.cons_val]
      norm_num
    have loss := (log_le_sub_one_of_pos (by positivity)).trans ratio
    rw [log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at loss
    rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [base,loss]
  refine lt_of_lt_of_le ?_ (asym_rms_lower d 1 (a := 9) (b := 512) (by norm_num)
    (by norm_num) 1034 (by norm_num) hd (r := 1) (by simp)
    (by linarith only [scale,demand]))
  simp only [Nat.cast_ofNat,Nat.cast_one]
  linarith only [mass,scale,demand]

#print axioms asym_example_lower
end ATG.Geo
