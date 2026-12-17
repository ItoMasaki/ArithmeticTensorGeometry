import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A lower bound on the exponential mass of four normalized side
lengths in terms of their root mean square. -/
namespace ATG.Geo
open Real Finset

/-- For q R ≥ 1 the tangent at R² to u ↦ exp (2 q √u) is a global
lower bound, even on the part of the curve near zero. -/
theorem rms_tangent {s R x : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : 1 ≤ (log 2 * x / 2) * R) :
    (2:ℝ) ^ (x * R) * (R^2 + (log 2 * x / 2) * R * (s^2 - R^2)) ≤
      R^2 * (2:ℝ) ^ (x * s) := by
  let q := log 2 * x / 2
  let u := q * (s - R)
  have tangent : R^2 + q * R * (s^2 - R^2) ≤ R^2 * exp u ^ 2 := by
    have lin := mul_le_mul_of_nonneg_left (add_one_le_exp u) (mul_nonneg hR hs)
    have sq := sq_nonneg (R * exp u - s)
    have slack := mul_nonneg (sub_nonneg.mpr (show 1 ≤ q * R from h)) (sq_nonneg (s-R))
    unfold u at *
    linarith only [lin,sq,slack]
  have shift : (2:ℝ) ^ (x * R) * exp u ^ 2 = (2:ℝ) ^ (x * s) := by
    simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),pow_two,← exp_add]
    unfold u q
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left tangent (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (x * R))).trans
    (by rw [mul_left_comm,shift])

theorem rms_side_mass (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) (cover : 2 ≤ ∑ i, s i)
    (x : ℝ) (hx : 8 ≤ x) :
    4 * (2:ℝ) ^ (x * Real.sqrt ((∑ i, s i ^ 2) / 4)) ≤ ∑ i, (2:ℝ) ^ (x * s i) := by
  let R := Real.sqrt ((∑ i, s i ^ 2) / 4)
  have hR : 0 ≤ R := sqrt_nonneg _
  have sq : R^2 = (∑ i, s i ^ 2) / 4 :=
    sq_sqrt (div_nonneg (sum_nonneg fun i _ => sq_nonneg (s i)) (by norm_num))
  have half : 1/2 ≤ R := by
    have bound := sum_le_sum (s := univ) (fun i _ =>
      show s i - 1/4 ≤ s i ^ 2 by linarith only [sq_nonneg (s i - 1/2)])
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] at bound
    nlinarith only [cover,bound,sq,hR]
  have log_half : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have slope : 1 ≤ (log 2 * x / 2) * R := by
    have prod := mul_le_mul log_half hx (by norm_num) (by positivity)
    exact le_trans (by norm_num : (1:ℝ) ≤ ((1/2) * 8 / 2) * (1/2))
      (mul_le_mul (div_le_div_of_nonneg_right prod (by norm_num)) half
        (by norm_num) (by positivity))
  have sum := sum_le_sum (s := univ) fun i _ => rms_tangent (hs i) hR slope
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at sum
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < R by linarith) 2)
  have cancel : (∑ i, s i ^ 2) - 4 * R^2 = 0 := by linarith only [sq]
  rw [cancel,mul_zero,add_zero] at sum
  change R ^ 2 * (4 * (2:ℝ) ^ (x * R)) ≤ _
  linarith only [sum]

#print axioms rms_tangent
#print axioms rms_side_mass
end ATG.Geo
