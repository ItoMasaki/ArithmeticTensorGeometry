import GeoGaussData
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The Gaussian measure of a sector in the real plane. Using open
half-spaces allows the angular calculation to include both endpoints. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory Set
open scoped InnerProductSpace ENNReal Real

def wedgeDir (θ : ℝ) : ℂ := ⟨Real.sin θ, -Real.cos θ⟩

private def radialFactor : ℝ :=
  (ENNReal.ofReal (((π / (1/2)) ^ ((Module.finrank ℝ ℂ : ℝ)/2))⁻¹)).toReal *
    ∫ r in Ioi (0 : ℝ), r * Real.exp (-(1/2 : ℝ)*r^2)

private theorem polar_factor (f : ℂ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ p ∈ polarCoord.target, f (Complex.polarCoord.symm p) = g p.2) :
    (∫ z, f z ∂normalLaw ℂ) = radialFactor * ∫ x in Ioo (-π) π, g x := by
  rw [normalLaw,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← Complex.integral_comp_polarCoord_symm,smul_eq_mul,radialFactor,mul_assoc,
    ← setIntegral_prod_mul]
  congr 1
  apply setIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  dsimp only
  rw [hf p hp,Complex.norm_polarCoord_symm,sq_abs,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul,smul_eq_mul,mul_assoc]

private theorem radial_normalized : radialFactor * (2 * π) = 1 := by
  have h := polar_factor (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  rw [setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
    smul_eq_mul,mul_one,show π - -π = 2 * π by ring] at h
  simpa using h.symm

private theorem pos_sin {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (-π) π) :
    0 < r * Real.sin x ↔ 0 < x := by
  rw [mul_pos_iff_of_pos_left hr]
  constructor
  · intro h
    by_contra! h'
    exact (not_le.mpr h) (Real.sin_nonpos_of_nonnpos_of_neg_pi_le h' hx.1.le)
  · exact fun h => Real.sin_pos_of_pos_of_lt_pi h hx.2

private theorem sector_indicator {θ : ℝ} (h : 0 ≤ θ) (h' : θ ≤ π)
    (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    posGate ⟪Complex.polarCoord.symm p,Complex.I⟫_ℝ *
      posGate ⟪Complex.polarCoord.symm p,wedgeDir θ⟫_ℝ =
      (Ioo 0 θ).indicator (fun _ => (1:ℝ)) p.2 := by
  have hr : 0 < p.1 := hp.1
  have hx : p.2 ∈ Ioo (-π) π := hp.2
  have first : ⟪Complex.polarCoord.symm p,Complex.I⟫_ℝ = p.1 * Real.sin p.2 := by
    simp [Complex.inner,← Complex.ofReal_sin]
  have second : ⟪Complex.polarCoord.symm p,wedgeDir θ⟫_ℝ = p.1 * Real.sin (θ - p.2) := by
    simp [Complex.inner,wedgeDir,Real.sin_sub,← Complex.ofReal_sin,← Complex.ofReal_cos]
    ring
  simp only [first,second,posGate,pos_sin hr hx]
  by_cases hx' : 0 < p.2
  · have hs : θ - p.2 ∈ Ioo (-π) π := ⟨by linarith [hx.2], by linarith⟩
    simp [pos_sin hr hs,sub_pos,Set.indicator,hx']
  · simp [Set.indicator,hx']

theorem normal_sector {θ : ℝ} (h : 0 ≤ θ) (h' : θ ≤ Real.pi) :
    (∫ z : ℂ, posGate ⟪z,Complex.I⟫_ℝ * posGate ⟪z,wedgeDir θ⟫_ℝ ∂normalLaw ℂ) =
      θ / (2*Real.pi) := by
  have sub : Ioo 0 θ ⊆ Ioo (-π) π :=
    Ioo_subset_Ioo (neg_nonpos.mpr Real.pi_pos.le) h'
  rw [polar_factor _ _ (sector_indicator h h'),setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right sub,setIntegral_const,Real.volume_real_Ioo_of_le h,
    sub_zero,smul_eq_mul,mul_one]
  apply (eq_div_iff (by positivity : (2 : ℝ) * π ≠ 0)).mpr
  rw [mul_right_comm,radial_normalized,one_mul]

#print axioms normal_sector
end ATG.Geo
