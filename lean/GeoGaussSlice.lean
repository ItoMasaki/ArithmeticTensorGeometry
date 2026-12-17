import GeoGaussData

/-! A moving half-line cuts out an oriented interval. Its Gaussian mass
per unit displacement is uniformly bounded by the density at zero. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory ProbabilityTheory Filter Topology

def sliceQuotient (a t : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ s, (posGate (s + t*a) - posGate s) * g s ∂gaussianReal 0 1) / t

private theorem slice_interval (a t : ℝ) (g : ℝ → ℝ) :
    sliceQuotient a t g = (∫ s in -(t*a)..0, gaussianPDFReal 0 1 s * g s) / t := by
  rw [sliceQuotient, integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1
  have shift (s : ℝ) : 0 < s + t*a ↔ -(t*a) < s := by
    constructor <;> intro h <;> linarith
  rcases le_total (-(t*a)) 0 with h | h
  · rw [intervalIntegral.integral_of_le h, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    rcases lt_or_ge 0 s with hs | hs
    · simp [posGate, shift, Set.indicator, h.trans_lt hs, hs, not_le.mpr hs]
    rcases lt_or_ge (-(t*a)) s with hy | hy
    · simp [posGate, shift, Set.indicator, hy, hs, not_lt.mpr hs]
    · simp [posGate, shift, Set.indicator, not_lt.mpr hy, not_lt.mpr hs]
  · rw [intervalIntegral.integral_of_ge h, ← integral_indicator measurableSet_Ioc, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with s
    rcases lt_or_ge (-(t*a)) s with hs | hs
    · simp [posGate, shift, Set.indicator, h.trans_lt hs, hs, not_le.mpr hs]
    rcases lt_or_ge 0 s with hy | hy
    · simp [posGate, shift, Set.indicator, hy, hs, not_lt.mpr hs]
    · simp [posGate, shift, Set.indicator, not_lt.mpr hy, not_lt.mpr hs]

theorem slice_bound (a t : ℝ) (g : ℝ → ℝ)
    (hb : ∀ s, |g s| ≤ 1) (ht : t ≠ 0) :
    |sliceQuotient a t g| ≤ |a| / Real.sqrt (2*Real.pi) := by
  rw [slice_interval, abs_div, div_le_iff₀ (abs_pos.mpr ht), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (Real.sqrt (2*Real.pi))⁻¹) ?_).trans_eq ?_
  · intro s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    refine (mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hb s)).trans ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  · rw [zero_sub, neg_neg, abs_mul]
    ring

private theorem constant_slice_deriv (a c : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ s in -(t*a)..0, gaussianPDFReal 0 1 s * c)
      (a*c / Real.sqrt (2*Real.pi)) 0 := by
  have h : Continuous (fun s => gaussianPDFReal 0 1 s * c) := by
    unfold gaussianPDFReal
    fun_prop
  have d := intervalIntegral.integral_hasDerivAt_left
    (h.intervalIntegrable (-(0*a)) 0) (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  have eq : -(gaussianPDFReal 0 1 (-(0*a)) * c) * -(1*a) =
      a*c / Real.sqrt (2*Real.pi) := by
    simp [gaussianPDFReal]
    ring
  rw [← eq]
  exact d.comp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const a).neg

theorem slice_limit (a : ℝ) (g : ℝ → ℝ → ℝ) (c : ℝ)
    (hl : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), g x.1 x.2 = c) :
    Tendsto (fun t => sliceQuotient a t (g t)) (𝓝[≠] 0)
      (𝓝 (a*c / Real.sqrt (2*Real.pi))) := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hl
  have ht : Tendsto (fun t : ℝ => -(t*a)) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const a).neg
  have hv' := (ht.uIcc tendsto_const_nhds).eventually (eventually_smallSets_subset.mpr hv)
  refine (constant_slice_deriv a c).tendsto_slope_zero.congr' ?_
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hu, hv'] with t htu htv
  simp only [zero_add, zero_mul, neg_zero, intervalIntegral.integral_same,
    sub_zero, smul_eq_mul, slice_interval, div_eq_inv_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [show g t s = c from h (show (t,s) ∈ u ×ˢ v from ⟨htu,htv hs⟩)]

#print axioms slice_bound
#print axioms slice_limit
end ATG.Geo
