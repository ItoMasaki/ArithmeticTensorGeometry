import GeoGaussSplit
import GeoGaussSlice

/-! First variation of a single face of a Gaussian cone. Resampling
the normal component reduces the moving boundary to a scalar slice.
The other two half-spaces are locally constant on almost every slice. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gateDiff (e u v : E) (a b c t : ℝ) (z : E) : ℝ :=
  (posGate (⟪z,e⟫_ℝ + t*a) - posGate ⟪z,e⟫_ℝ) *
    (posGate (⟪z,u⟫_ℝ + t*b) * posGate (⟪z,v⟫_ℝ + t*c))

private theorem gate_pair_bound (x y : ℝ) : |posGate x * posGate y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (abs_posGate_le _) (abs_nonneg _) (abs_posGate_le _)

private def sliceGates (e u v z : E) (b c t s : ℝ) : ℝ :=
  posGate (⟪normalAxis e z s,u⟫_ℝ + t*b) *
    posGate (⟪normalAxis e z s,v⟫_ℝ + t*c)

private theorem gate_local {e u z : E} (hu : ⟪z,reject e u⟫_ℝ ≠ 0) (b : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
      posGate (⟪normalAxis e z x.2,u⟫_ℝ + x.1*b) = posGate ⟪z,reject e u⟫_ℝ := by
  let f (x : ℝ × ℝ) := ⟪normalAxis e z x.2,u⟫_ℝ + x.1*b
  have hf : Continuous f := by unfold f normalAxis; fun_prop
  have h : Tendsto f (𝓝 (0,0)) (𝓝 ⟪z,reject e u⟫_ℝ) := by
    simpa only [show f (0,0) = ⟪z,reject e u⟫_ℝ by simp [f,normal_axis_zero]]
      using hf.tendsto (0,0)
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · filter_upwards [h.eventually (eventually_lt_nhds hneg)] with x hx
    exact (if_neg (not_lt.mpr hx.le)).trans (if_neg (not_lt.mpr hneg.le)).symm
  · filter_upwards [h.eventually (eventually_gt_nhds hpos)] with x hx
    exact (if_pos hx).trans (if_pos hpos).symm

private theorem posGate_scale (x r : ℝ) (hr : 0 < r) : posGate (x*r) = posGate x := by
  simp only [posGate,mul_pos_iff_of_pos_right hr]

private theorem gateDiff_slice {e : E} (he : e ≠ 0) (u v z : E) (a b c t : ℝ) :
    (∫ s, gateDiff e u v a b c t (normalAxis e z s) ∂gaussianReal 0 1) / t =
      sliceQuotient (a / ‖e‖) t (sliceGates e u v z b c t) := by
  have h := norm_pos_iff.mpr he
  unfold sliceQuotient
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [gateDiff,normal_axis_inner he,
    show s * ‖e‖ + t*a = (s + t*(a / ‖e‖))*‖e‖ by
      rw [add_mul,mul_assoc t,div_mul_cancel₀ _ h.ne'],
    posGate_scale _ _ h,posGate_scale _ _ h,sliceGates]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gateDiff_integrable (e u v : E) (a b c t : ℝ) :
    Integrable (gateDiff e u v a b c t) (normalLaw E) := by
  refine (integrable_const (2 : ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold gateDiff; fun_prop)) ?_
  filter_upwards with z
  rw [gateDiff,Real.norm_eq_abs,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (gate_pair_bound _ _)).trans ?_
  exact (abs_sub _ _).trans ((add_le_add (abs_posGate_le _) (abs_posGate_le _)).trans
    (by norm_num))

theorem gateDiff_limit {e u v : E} (he : e ≠ 0)
    (hu : reject e u ≠ 0) (hv : reject e v ≠ 0) (a b c : ℝ) :
    Tendsto (fun t => (∫ z, gateDiff e u v a b c t z ∂normalLaw E) / t)
      (𝓝[≠] 0) (𝓝 ((a/‖e‖) * (∫ z, posGate ⟪z,reject e u⟫_ℝ *
        posGate ⟪z,reject e v⟫_ℝ ∂normalLaw E) / Real.sqrt (2*Real.pi))) := by
  let axis (x : E × ℝ) := normalAxis e x.1 x.2
  have ha : MeasurePreserving axis ((normalLaw E).prod (gaussianReal 0 1)) (normalLaw E) :=
    ⟨by unfold axis normalAxis reject; fun_prop,normal_axis_law he⟩
  have hi (t : ℝ) : Integrable (gateDiff e u v a b c t ∘ axis)
      ((normalLaw E).prod (gaussianReal 0 1)) := by
    have h := gateDiff_integrable e u v a b c t
    exact (ha.integrable_comp h.aestronglyMeasurable).mpr h
  let F (t : ℝ) (z : E) := (∫ s, gateDiff e u v a b c t
    (normalAxis e z s) ∂gaussianReal 0 1) / t
  have split (t : ℝ) : (∫ z, gateDiff e u v a b c t z ∂normalLaw E) / t =
      ∫ z, F t z ∂normalLaw E := by
    rw [← ha.map_eq,integral_map ha.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (by unfold gateDiff; fun_prop)),
      ha.map_eq,integral_prod (fun x => gateDiff e u v a b c t (axis x)) (hi t)]
    unfold F
    rw [integral_div]
  simp_rw [split]
  rw [← integral_const_mul,← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => |a / ‖e‖| / Real.sqrt (2*Real.pi)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      ((hi t).integral_prod_left.div_const t).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    filter_upwards with z
    unfold F
    rw [Real.norm_eq_abs,gateDiff_slice he]
    exact slice_bound _ _ _
      (fun _ => gate_pair_bound _ _) ht
  · filter_upwards [normal_ae_ne_zero hu,normal_ae_ne_zero hv] with z hz hz'
    simp_rw [F,gateDiff_slice he]
    apply slice_limit
    filter_upwards [gate_local hz b,gate_local hz' c] with x hx hx'
    exact congrArg₂ (· * ·) hx hx'

#print axioms gateDiff_limit
end ATG.Geo
