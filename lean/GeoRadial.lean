import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! An explicit rotation-invariant projection law. The ball has radius
two so every unit vector is in its interior. Dividing by the absolute
first moment on a unit vector normalizes all pairwise distances. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory Metric
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def ballMeasure (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.restrict (ball (0 : E) 2)

private theorem preserves_ball (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving T (ballMeasure E) (ballMeasure E) := by
  have ht : T ⁻¹' ball (0 : E) 2 = ball (0 : E) 2 := by
    ext z
    simp [mem_ball]
  have h := Measure.restrict_map (μ := volume) T.measurePreserving.measurable
    (measurableSet_ball (x := (0 : E)) (ε := 2))
  rw [ht,T.measurePreserving.map_eq] at h
  exact ⟨T.measurePreserving.measurable,h.symm⟩

private theorem unit_moment {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ z, |⟪z,u⟫_ℝ| ∂ballMeasure E) = ∫ z, |⟪z,v⟫_ℝ| ∂ballMeasure E := by
  let T : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {u-v})ᗮ.reflection
  have hT : T u = v := Submodule.reflection_sub (hu.trans hv.symm)
  have eq := (preserves_ball T).integral_comp T.toMeasurableEquiv.measurableEmbedding
    (fun z => |⟪z,T u⟫_ℝ|)
  simp only [T.inner_map_map] at eq
  rwa [hT] at eq

theorem radial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ μ : Measure E, ∃ c : ℝ, 0 < c ∧ (∀ v : E, Integrable (fun z => ⟪z,v⟫_ℝ) μ) ∧
      (∀ v : E, c * (∫ z, |⟪z,v⟫_ℝ| ∂μ) = ‖v‖) ∧ MeasurePreserving (fun z : E => -z) μ μ := by
  obtain ⟨w,hw⟩ := exists_ne (0 : E)
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have cont (v : E) : Continuous (fun z => ⟪z,v⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hi (v : E) : Integrable (fun z => ⟪z,v⟫_ℝ) (ballMeasure E) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 2)
      (cont v).continuousOn).mono_set ball_subset_closedBall
  let a := ∫ z, |⟪z,u⟫_ℝ| ∂ballMeasure E
  have ha : 0 < a := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (hi u).abs).mpr
    have h : IsOpen (Function.support (fun z => |⟪z,u⟫_ℝ|)) :=
      isOpen_ne_fun (cont u).abs continuous_const
    apply (h.inter isOpen_ball).measure_pos volume
    refine ⟨u,?_,?_⟩
    · simp [Function.mem_support,real_inner_self_eq_norm_sq,hu]
    · simp [mem_ball,hu]
  refine ⟨ballMeasure E,a⁻¹,inv_pos.mpr ha,hi,?_,preserves_ball (LinearIsometryEquiv.neg ℝ)⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let y := ‖v‖⁻¹ • v
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have scale : ‖v‖ • y = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  have lin (z : E) : |⟪z,v⟫_ℝ| = ‖v‖ * |⟪z,y⟫_ℝ| := by
    have eq := real_inner_smul_right z y ‖v‖
    rw [scale] at eq
    rw [eq,abs_mul,abs_of_nonneg (norm_nonneg v)]
  simp only [lin,integral_const_mul,unit_moment hy hu]
  change a⁻¹ * (‖v‖ * a) = _
  rw [mul_comm ‖v‖,inv_mul_cancel_left₀ ha.ne']

#print axioms radial
end ATG.Geo
