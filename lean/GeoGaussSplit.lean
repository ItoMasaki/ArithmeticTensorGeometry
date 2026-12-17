import GeoGaussData

/-! Replacing the component along one axis by an independent standard
Gaussian preserves the standard Gaussian law. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normal_axis_inner {e : E} (he : e ≠ 0) (z : E) (s : ℝ) :
    ⟪normalAxis e z s,e⟫_ℝ = s * ‖e‖ := by
  have h := norm_ne_zero_iff.mpr he
  rw [normalAxis,reject,inner_add_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem normal_axis_zero (e z v : E) :
    ⟪normalAxis e z 0,v⟫_ℝ = ⟪z,reject e v⟫_ℝ := by
  simp only [normalAxis,zero_div,zero_smul,add_zero,reject,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm v e]
  ring

theorem normal_axis_pair (e z v : E) (s : ℝ) :
    ⟪normalAxis e z s,v⟫_ℝ = ⟪z,reject e v⟫_ℝ + (⟪v,e⟫_ℝ / ‖e‖) * s := by
  rw [← normal_axis_zero,normalAxis,normalAxis,zero_div,zero_smul,add_zero,
    inner_add_left,real_inner_smul_left,real_inner_comm v e]
  ring

private theorem reject_sq {e : E} (he : e ≠ 0) (v : E) :
    ‖reject e v‖^2 + (⟪v,e⟫_ℝ / ‖e‖)^2 = ‖v‖^2 := by
  have h := norm_ne_zero_iff.mpr he
  rw [reject,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normal_ae_ne_zero {v : E} (hv : v ≠ 0) :
    ∀ᵐ z ∂normalLaw E, ⟪z,v⟫_ℝ ≠ 0 := by
  refine ae_of_ae_map (f := fun z => ⟪z,v⟫_ℝ) (p := fun x => x ≠ 0) (by fun_prop) ?_
  rw [normal_projection,ae_iff]
  simp only [ne_eq,not_not,Set.setOf_eq_eq_singleton]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  apply gaussianReal_absolutelyContinuous _ one_ne_zero
  have eq : (‖v‖ * ·) ⁻¹' ({0} : Set ℝ) = {0} := by
    ext s
    simp [norm_ne_zero_iff.mpr hv]
  rw [eq,measure_singleton]

theorem normal_axis_law {e : E} (he : e ≠ 0) :
    ((normalLaw E).prod (gaussianReal 0 1)).map (fun x => normalAxis e x.1 x.2) =
      normalLaw E := by
  apply Measure.ext_of_charFun
  funext v
  let a := ⟪v,e⟫_ℝ / ‖e‖
  have eq : charFun (((normalLaw E).prod (gaussianReal 0 1)).map
      (fun x => normalAxis e x.1 x.2)) v =
      charFun (normalLaw E) (reject e v) * charFun (gaussianReal 0 1) a := by
    rw [charFun_apply,charFun_apply (reject e v),charFun_apply_real,
      integral_map (by unfold normalAxis reject; fun_prop)
        (Measurable.aestronglyMeasurable (by fun_prop)),
      ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [normal_axis_pair,Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
  have sq : (‖reject e v‖ : ℂ)^2 + (a : ℂ)^2 = (‖v‖ : ℂ)^2 := by
    exact_mod_cast reject_sq he v
  rw [eq,normal_char,charFun_gaussianReal,normal_char,← Complex.exp_add,← sq]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,NNReal.coe_one,Complex.ofReal_one,one_mul]
  congr 1
  ring

#print axioms normal_axis_law
#print axioms normal_ae_ne_zero
end ATG.Geo
