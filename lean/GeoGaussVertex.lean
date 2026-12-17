import GeoGaussTilt
import GeoGaussCone
import GeoGaussWedge

/-! Compute the first moment on a vertex cone in two ways. Translating
the density gives its Gaussian moment. Telescoping the three moving
half-spaces gives the three incident edge terms. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def vertexCone (a b c d : E) : Set E :=
  {z | 0 < ⟪z,a-b⟫_ℝ ∧ 0 < ⟪z,a-c⟫_ℝ ∧ 0 < ⟪z,a-d⟫_ℝ}

private theorem gate_product (a b c d z : E) :
    (vertexCone a b c d).indicator (fun _ => (1:ℝ)) z =
      posGate ⟪z,a-b⟫_ℝ * posGate ⟪z,a-c⟫_ℝ * posGate ⟪z,a-d⟫_ℝ := by
  simp only [Set.indicator,vertexCone,Set.mem_setOf_eq,posGate]
  split_ifs <;> simp_all

private theorem gate_telescope (a b c d z : E) (t : ℝ) :
    (vertexCone a b c d).indicator (fun _ => (1:ℝ)) (z + t • a) -
    (vertexCone a b c d).indicator (fun _ => (1:ℝ)) z =
      gateDiff (a-b) (a-c) (a-d) ⟪a,a-b⟫_ℝ ⟪a,a-c⟫_ℝ ⟪a,a-d⟫_ℝ t z +
      gateDiff (a-c) (a-b) (a-d) ⟪a,a-c⟫_ℝ 0 ⟪a,a-d⟫_ℝ t z +
      gateDiff (a-d) (a-b) (a-c) ⟪a,a-d⟫_ℝ 0 0 t z := by
  simp only [gate_product,inner_add_left,real_inner_smul_left,gateDiff,mul_zero,add_zero]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem vertexCone_measurable (a b c d : E) : MeasurableSet (vertexCone a b c d) := by
  have h (v : E) : MeasurableSet {z | 0 < ⟪z,v⟫_ℝ} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact (h (a-b)).inter ((h (a-c)).inter (h (a-d)))

private theorem shift_int (A : Set E) (h : MeasurableSet A) (a : E) (t : ℝ) :
    Integrable (fun z => A.indicator (fun _ => (1:ℝ)) (z + t • a)) (normalLaw E) := by
  refine (integrable_const (1:ℝ)).mono'
    (((measurable_const.indicator h).comp (show Measurable (fun z => z + t • a)
      by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with z
  by_cases hz : z + t • a ∈ A <;> simp [hz]

private theorem translated_difference (a b c d : E) (t : ℝ) :
    t⁻¹ * ((∫ z, (vertexCone a b c d).indicator (fun _ => (1:ℝ)) (z + t • a) ∂normalLaw E) -
      ∫ z, (vertexCone a b c d).indicator (fun _ => (1:ℝ)) z ∂normalLaw E) =
    (∫ z, gateDiff (a-b) (a-c) (a-d) ⟪a,a-b⟫_ℝ ⟪a,a-c⟫_ℝ ⟪a,a-d⟫_ℝ t z ∂normalLaw E) / t +
    (∫ z, gateDiff (a-c) (a-b) (a-d) ⟪a,a-c⟫_ℝ 0 ⟪a,a-d⟫_ℝ t z ∂normalLaw E) / t +
    (∫ z, gateDiff (a-d) (a-b) (a-c) ⟪a,a-d⟫_ℝ 0 0 t z ∂normalLaw E) / t := by
  have hm := vertexCone_measurable a b c d
  rw [← integral_sub (shift_int _ hm a t) ((integrable_const _).indicator hm)]
  simp_rw [gate_telescope]
  rw [integral_add ((gateDiff_integrable ..).add'' (gateDiff_integrable ..)) (gateDiff_integrable ..),
    integral_add (gateDiff_integrable ..) (gateDiff_integrable ..)]
  ring

theorem vertex_moment {a b c d : E} (h : vertexOK a b c d) :
    Real.sqrt (2*Real.pi) * (∫ z in vertexCone a b c d, ⟪z,a⟫_ℝ ∂normalLaw E) =
      vertexTerm a b c d := by
  have deriv := (normal_shift_deriv _ (vertexCone_measurable a b c d) a).tendsto_slope_zero
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,translated_difference] at deriv
  have face {x y w : E} (ok : edgeOK a x y w) (r s : ℝ) :
      Tendsto (fun t => (∫ z, gateDiff (a-x) (a-y) (a-w) ⟪a,a-x⟫_ℝ r s t z ∂normalLaw E) / t)
        (𝓝[≠] 0) (𝓝 (directed a x y w / Real.sqrt (2*Real.pi))) := by
    have f := gateDiff_limit ok.1 ok.2.1 ok.2.2 ⟪a,a-x⟫_ℝ r s
    rw [normal_wedge ok.2.1 ok.2.2] at f
    exact f
  have faces := ((face h.1 ⟪a,a-c⟫_ℝ ⟪a,a-d⟫_ℝ).add (face h.2.1 0 ⟪a,a-d⟫_ℝ)).add
    (face h.2.2 0 0)
  rw [tendsto_nhds_unique deriv faces,← add_div,← add_div,mul_div_cancel₀ _ (by positivity)]
  rfl

#print axioms vertex_moment
end ATG.Geo
