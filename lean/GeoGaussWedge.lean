import GeoGaussPolar

/-! A pair of Gaussian projections has a law determined by its Gram
matrix. Matching the two directions to a planar sector gives the
intersection probability even for parallel and antiparallel normals. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def jointProj (u v z : E) : ℂ :=
  (⟪z,u⟫_ℝ : ℂ) + (⟪z,v⟫_ℝ : ℂ) * Complex.I

private theorem joint_char (u v : E) (t : ℂ) :
    charFun ((normalLaw E).map (jointProj u v)) t =
      Complex.exp (-(‖t.re • u + t.im • v‖ : ℂ)^2 / 2) := by
  rw [← normal_char,charFun_apply,charFun_apply,
    integral_map (by unfold jointProj; fun_prop)
      (Measurable.aestronglyMeasurable (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with z
  simp [jointProj,Complex.inner,inner_add_right,real_inner_smul_right]

private theorem joint_gates (u v : E) :
    (∫ z : ℂ, posGate z.re * posGate z.im ∂(normalLaw E).map (jointProj u v)) =
      ∫ z, posGate ⟪z,u⟫_ℝ * posGate ⟪z,v⟫_ℝ ∂normalLaw E := by
  rw [integral_map (by unfold jointProj; fun_prop)
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp [jointProj]

private theorem joint_congr (u v : E) (a b : ℂ)
    (hu : ‖u‖ = ‖a‖) (hv : ‖v‖ = ‖b‖) (huv : ⟪u,v⟫_ℝ = ⟪a,b⟫_ℝ) :
    (normalLaw E).map (jointProj u v) = (normalLaw ℂ).map (jointProj a b) := by
  apply Measure.ext_of_charFun
  funext t
  have eq : ‖t.re • u + t.im • v‖ = ‖t.re • a + t.im • b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,hu,hv,huv]
  rw [joint_char,joint_char,eq]

private theorem wedgeDir_norm (θ : ℝ) : ‖wedgeDir θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,wedgeDir]
  simp only [neg_sq,← sq,Real.sin_sq_add_cos_sq,one_pow]

private theorem gate_scale (a x : ℝ) (ha : 0 < a) : posGate (a*x) = posGate x := by
  simp [posGate,mul_pos_iff_of_pos_left ha]

theorem normal_wedge {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∫ z, posGate ⟪z,u⟫_ℝ * posGate ⟪z,v⟫_ℝ ∂normalLaw E) = wedgeFraction u v := by
  let θ := Real.arccos (-⟪u,v⟫_ℝ / (‖u‖ * ‖v‖))
  have pu := norm_pos_iff.mpr hu
  have pv := norm_pos_iff.mpr hv
  have h := mul_pos pu pv
  have hθ : Real.cos θ = -⟪u,v⟫_ℝ / (‖u‖ * ‖v‖) := by
    obtain ⟨hl,hr⟩ := abs_le.mp (abs_real_inner_le_norm u v)
    apply Real.cos_arccos
    · rw [le_div_iff₀ h]
      linarith
    · rw [div_le_iff₀ h]
      linarith
  have dot : ⟪u,v⟫_ℝ = ⟪‖u‖ • Complex.I, ‖v‖ • wedgeDir θ⟫_ℝ := by
    rw [real_inner_smul_left,real_inner_smul_right,Complex.inner]
    simp [wedgeDir,hθ]
    field_simp
    ring
  have law := joint_congr u v (‖u‖ • Complex.I) (‖v‖ • wedgeDir θ)
    (by simp [norm_smul]) (by simp [norm_smul,wedgeDir_norm]) dot
  rw [← joint_gates,law,joint_gates]
  simp only [real_inner_smul_right,gate_scale _ _ pu,gate_scale _ _ pv]
  exact normal_sector (Real.arccos_nonneg _) (Real.arccos_le_pi _)

#print axioms normal_wedge
end ATG.Geo
