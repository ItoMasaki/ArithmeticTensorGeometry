import GeoAsymData

/-! The inverse squares of the capacities turn the second moment of
the four scores into the unweighted second moment of the side lengths. -/
noncomputable section
namespace ATG.Geo
open Real Finset

def invSquareSum (d : Fin 4 → ℕ) : ℝ := ∑ i, (1:ℝ) / (d i : ℝ)^2

theorem invSquareSum_pos (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) : 0 < invSquareSum d := by
  apply sum_pos _ univ_nonempty
  intro i _
  have := hd i
  positivity

private theorem rms_weighted_mass (d : Fin 4 → ℕ) (l : ℕ) (hl : 0 < l)
    (hd : ∀ i, l ≤ d i) (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) (R : ℝ) (hR : 4 ≤ R)
    (sq : R^2 * invSquareSum d = ∑ i, s i ^ 2) :
    (l:ℝ)^2 * invSquareSum d * (2:ℝ)^R ≤ ∑ i, (2:ℝ) ^ ((d i:ℝ) * s i) := by
  have log_half : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have slope : 1 ≤ (log 2 * 1 / 2) * R := by
    linarith only [mul_le_mul log_half hR (by norm_num) (by positivity)]
  let w (i : Fin 4) := (1:ℝ) / (d i:ℝ)^2
  have tangent (i : Fin 4) :
      (2:ℝ) ^ R * (R^2 * w i + (log 2 / 2) * R * (s i^2 - R^2 * w i)) ≤
        R^2 * (w i * (2:ℝ) ^ ((d i:ℝ) * s i)) := by
    have di : 0 < (d i:ℝ) := by exact_mod_cast hl.trans_le (hd i)
    have moment : ((d i:ℝ) * s i)^2 * w i = s i ^ 2 := by
      unfold w
      field_simp
      ring
    have t := mul_le_mul_of_nonneg_right (rms_tangent (mul_nonneg di.le (hs i))
      (by linarith only [hR] : 0 ≤ R) slope) (show 0 ≤ w i by unfold w; positivity)
    simp only [one_mul,mul_one] at t
    rw [← moment]
    linarith only [t]
  have sum := sum_le_sum (s := univ) (fun i _ => tangent i)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at sum
  change R^2 * (∑ i, w i) = _ at sq
  rw [← sq,sub_self,mul_zero,add_zero] at sum
  have weighted : invSquareSum d * (2:ℝ)^R ≤ ∑ i, w i * (2:ℝ)^((d i:ℝ) * s i) := by
    apply le_of_mul_le_mul_left _ (pow_pos (show 0 < R by linarith only [hR]) 2)
    rw [mul_comm (invSquareSum d),← mul_assoc,mul_comm (R^2),mul_assoc]
    exact sum
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left weighted (sq_nonneg (l:ℝ))).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  have di : 0 < (d i:ℝ) := by exact_mod_cast hl.trans_le (hd i)
  rw [show w i = 1 / (d i:ℝ)^2 from rfl,← mul_div_assoc,mul_one,
    div_le_one (pow_pos di 2)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hd i)) 2

theorem asym_rms_log (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) (d : Fin 4 → ℕ)
    (l : ℕ) (hl : 8 ≤ l) (hd : ∀ i, l ≤ d i) :
    2 * sideRms P / Real.sqrt (invSquareSum d) + Real.log ((l:ℝ)^2 * invSquareSum d) / Real.log 2 ≤
      Real.log ((∑ i, (2:ℝ) ^ ((d i:ℝ) * normalizedSides P i)) + 2) / Real.log 2 := by
  obtain ⟨hs,_,half⟩ := normalized_sides P pos
  have lp : 0 < l := by omega
  have S := invSquareSum_pos d (fun i => lp.trans_le (hd i))
  have root : sqrt (invSquareSum d) ≤ 1/4 := by
    refine (sqrt_le_iff).mpr ⟨by norm_num,?_⟩
    have each (i : Fin 4) : (1:ℝ) / (d i:ℝ)^2 ≤ 1 / 64 := by
      have di : (8:ℝ) ≤ d i := by exact_mod_cast hl.trans (hd i)
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [di])
    refine (sum_le_sum (s := univ) (fun i _ => each i)).trans ?_
    norm_num
  let R := 2 * sideRms P / sqrt (invSquareSum d)
  have hR : 4 ≤ R := (le_div_iff₀ (sqrt_pos.mpr S)).mpr (by linarith only [root,half])
  have sq : R^2 * invSquareSum d = ∑ i, normalizedSides P i ^ 2 := by
    unfold R sideRms
    rw [div_pow,sq_sqrt S.le,div_mul_cancel₀ _ S.ne',mul_pow,sq_sqrt
      (div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by norm_num))]
    ring
  have mass := rms_weighted_mass d l lp hd _ hs R hR sq
  have lower := log_le_log (by positivity) (mass.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)))
  rw [log_mul (by positivity) (by positivity),log_rpow (by norm_num : (0:ℝ) < 2)] at lower
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [lower]

#print axioms invSquareSum_pos
#print axioms asym_rms_log
end ATG.Geo
