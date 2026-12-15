import Mathlib.Probability.Distributions.Gaussian

/-! Absolute first moment in the convention for the Gaussian support
function. The integral on the positive half-line is computed by the
real specialization of the complex Gaussian antiderivative. -/
noncomputable section
namespace ATG.Geo
open ProbabilityTheory MeasureTheory Set

private theorem gaussian_half :
    (∫ t : ℝ in Ioi 0, t * Real.exp (-(1/2 : ℝ)*t^2)) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := ((1/2 : ℝ) : ℂ)) (by norm_num)
  rw [← RCLike.ofReal_inj (K := ℂ), ← integral_ofReal, ← RCLike.algebraMap_eq_ofReal,
    Complex.coe_algebraMap]
  simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat,
    mul_one_div_cancel (by norm_num : (2:ℂ) ≠ 0), inv_one] using h

private theorem gaussian_both :
    (∫ t : ℝ, |t| * Real.exp (-(1/2 : ℝ)*t^2)) = 2 := by
  let f (t : ℝ) := |t| * Real.exp (-(1/2 : ℝ)*t^2)
  have hf : Integrable f := by
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))).abs
  have right : ∫ t : ℝ in Ioi 0, f t = 1 := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) gaussian_half
    intro t ht
    simp only [f,abs_of_pos (show 0 < t from ht)]
  have left : ∫ t : ℝ in Iic 0, f t = 1 := by
    rw [integral_Iic_eq_integral_Iio,← right,
      ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self ((Ioi (0:ℝ)).indicator f)]
    apply integral_congr_ae
    filter_upwards with t
    simp [Set.indicator, f]
  change (∫ t : ℝ, f t) = _
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi,right,left]
  norm_num

theorem gaussian_moment :
    Integrable (fun t : ℝ => t) (gaussianReal 0 1) ∧
      Real.sqrt (2*Real.pi) * (∫ t : ℝ, |t| ∂gaussianReal 0 1) = 2 := by
  have result : Real.sqrt (2*Real.pi) * (∫ t : ℝ, |t| ∂gaussianReal 0 1) = 2 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_const_mul]
    refine Eq.trans (integral_congr_ae ?_) gaussian_both
    filter_upwards with t
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,mul_comm]
    congr 2
    ring
  refine ⟨?_,result⟩
  apply (integrable_norm_iff measurable_id.aestronglyMeasurable).mp
  by_contra bad
  have h : ¬ Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs,id_eq] using bad
  rw [integral_undef h,mul_zero] at result
  norm_num at result

#print axioms gaussian_moment
end ATG.Geo
