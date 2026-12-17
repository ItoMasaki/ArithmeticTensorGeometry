import GeoRmsPrice

/-! A bound valid for all nonnegative diagonal demands and all bit
counts. The side cycle alone gives a lower bound on the branch mass,
and each diagonal costs at most the full width per demand bit. -/
namespace ATG.Geo
open ATG.Precision Finset Real

private theorem side_mass_baseline (s : Fin 4 → ℝ) (cover : 2 ≤ ∑ i, s i) (d : ℕ) :
    4 * (2:ℝ) ^ ((d:ℝ)/2) ≤ ∑ i, (2:ℝ) ^ ((d:ℝ) * s i) := by
  let u := log 2 * (d:ℝ)
  have hu : 0 ≤ u := mul_nonneg (log_pos (by norm_num : (1:ℝ) < 2)).le (Nat.cast_nonneg _)
  simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← mul_div_assoc, ← mul_assoc]
  calc
    _ ≤ ∑ i, (u * s i - u/2 + 1) * exp (u/2) := by
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left cover hu]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq
        (by rw [← exp_add,sub_add_cancel])

theorem side_margin_baseline (P : Cuts (Fin 4)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d k : ℕ) :
    width P.w univ * ((k:ℝ) + log (4 * (2:ℝ) ^ ((d:ℝ)/2) + 2) / log 2 - (a+b)) ≤
      P.quoteSupply Clifford.S (sideBits d) k - diagonalCost P a b := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with z|pos
  · simp [diagonalCost,cutDistance,Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total z.symm]
  have mass := side_mass_baseline _ (normalized_sides P pos).2.1 d
  have pair (i j : Fin 4) : cutDistance P i j ≤ width P.w univ :=
    width_mono P.w P.nn (subset_univ _)
  rw [side_quote P pos,mul_sub,mul_comm _ (a+b),add_mul]
  refine sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) pos.le)
    (add_le_add (mul_le_mul_of_nonneg_left (pair 0 2) ha)
      (mul_le_mul_of_nonneg_left (pair 1 3) hb))
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (add_le_add_right mass 2))
    (log_pos (by norm_num : (1:ℝ) < 2)).le

#print axioms side_margin_baseline
end ATG.Geo
