import GeoGaussian

/-! The normalized Gaussian on a finite-dimensional real inner product
space, specified by density. Its Fourier transform determines the law
of every scalar projection, including the degenerate zero direction. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory ProbabilityTheory GaussianFourier
open scoped InnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def normalLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  ENNReal.ofReal (((Real.pi / (1/2)) ^ ((Module.finrank ℝ E : ℝ)/2))⁻¹) •
    volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-(1/2 : ℝ)*‖z‖^2)))

theorem normal_char (v : E) :
    charFun (normalLaw E) v = Complex.exp (-(‖v‖ : ℂ)^2 / 2) := by
  let C := (Real.pi / (1/2)) ^ ((Module.finrank ℝ E : ℝ)/2)
  have pos : 0 < C := by unfold C; positivity
  have fourier := integral_cexp_neg_mul_sq_norm_add
    (b := ((1/2 : ℝ) : ℂ)) (by norm_num) Complex.I v
  have const : ((Real.pi : ℂ) / ((1/2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) = (C : ℂ) := by
    unfold C
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [const,Complex.I_sq,
    show 4 * ((1/2 : ℝ) : ℂ) = 2 by norm_num,neg_one_mul] at fourier
  rw [charFun_apply,normalLaw,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr pos.le),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change C⁻¹ • _ = _
  rw [Complex.real_smul,Complex.ofReal_inv]
  refine Eq.trans (congrArg ((C:ℂ)⁻¹ * ·) ?_) (inv_mul_cancel_left₀ (by exact_mod_cast pos.ne') _)
  rw [← fourier]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,Complex.ofReal_exp,
    ← Complex.exp_add,real_inner_comm z v]
  push_cast
  congr 1
  ring

instance normal_probability : IsProbabilityMeasure (normalLaw E) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have eq := normal_char (0 : E)
  simpa [measureReal_def] using eq

theorem normal_projection (v : E) :
    (normalLaw E).map (fun z => ⟪z,v⟫_ℝ) = (gaussianReal 0 1).map (‖v‖ * ·) := by
  apply Measure.ext_of_charFun
  funext t
  have eq : charFun ((normalLaw E).map (fun z => ⟪z,v⟫_ℝ)) t = charFun (normalLaw E) (t • v) := by
    rw [charFun_apply_real,charFun_apply,
      integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [real_inner_smul_right,Complex.ofReal_mul]
  rw [eq,normal_char,charFun_map_mul,charFun_gaussianReal]
  simp only [norm_smul,Real.norm_eq_abs,Complex.ofReal_mul,mul_pow,
    ← Complex.ofReal_pow,sq_abs,Complex.ofReal_zero,mul_zero,zero_mul,
    NNReal.coe_one,Complex.ofReal_one,one_mul,zero_sub,neg_div]
  ring_nf

theorem normal_neg : MeasurePreserving (fun z : E => -z) (normalLaw E) (normalLaw E) := by
  refine ⟨measurable_neg,?_⟩
  apply Measure.ext_of_charFun
  funext v
  simpa only [neg_one_smul,normal_char,norm_neg] using
    (charFun_map_smul (μ := normalLaw E) (-1) v)

theorem normal_integrable (v : E) :
    Integrable (fun z => ⟪z,v⟫_ℝ) (normalLaw E) := by
  have h : Integrable (fun x : ℝ => x) ((normalLaw E).map (fun z => ⟪z,v⟫_ℝ)) := by
    rw [normal_projection]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (by fun_prop)).mpr
      (gaussian_moment.1.const_mul ‖v‖)
  exact h.comp_measurable (by fun_prop)

theorem normal_moment (v : E) :
    Real.sqrt (2*Real.pi) * (∫ z, |⟪z,v⟫_ℝ| ∂normalLaw E) = 2 * ‖v‖ := by
  have eq := congrArg (fun μ => ∫ t : ℝ, |t| ∂μ) (normal_projection v)
  dsimp only at eq
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at eq
  simp only [abs_mul,abs_of_nonneg (norm_nonneg v),integral_const_mul] at eq
  rw [eq,mul_left_comm,gaussian_moment.2,mul_comm]

theorem normal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ μ : Measure E, (∀ v : E, Integrable (fun z => ⟪z,v⟫_ℝ) μ) ∧
      (∀ v : E, Real.sqrt (2*Real.pi) * (∫ z, |⟪z,v⟫_ℝ| ∂μ) = 2 * ‖v‖) ∧
      MeasurePreserving (fun z : E => -z) μ μ :=
  ⟨normalLaw E,normal_integrable,normal_moment,normal_neg⟩

#print axioms normal_projection
#print axioms normal
end ATG.Geo
