import GeoGaussEdges
import GeoGramAmbiguity

/-! The regular tetrahedron selects an interior point of the interval
of full cut widths with six unit distances. -/
namespace ATG.Geo
open scoped Real

theorem unit_edge_width {D : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, i ≠ j → D i j = 1) :
    edgeWidth D = 3 * Real.arccos (-(1/3)) / π := by
  simp +decide only [edgeWidth,edgeAngle,h]
  have rad : (0:ℝ) ≤ 1^2 - ((1^2 + 1^2 - 1^2) / 2)^2 / 1^2 := by norm_num
  simp only [Real.mul_self_sqrt rad]
  norm_num
  ring

theorem unit_width_strict :
    3/2 < 3 * Real.arccos (-(1/3)) / π ∧ 3 * Real.arccos (-(1/3)) / π < 2 := by
  have lo := Real.arccos_lt_arccos (by norm_num : (-1:ℝ) ≤ -(1/3))
    (by norm_num : -(1/3 : ℝ) < 0) (by norm_num)
  have hi := Real.arccos_lt_arccos (by norm_num : (-1:ℝ) ≤ -(1/2))
    (by norm_num : -(1/2 : ℝ) < -(1/3)) (by norm_num)
  rw [Real.arccos_zero] at lo
  rw [Real.arccos_neg (1/2),← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hi
  rw [lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  exact ⟨by linarith only [lo],by linarith only [hi]⟩

#print axioms unit_edge_width
#print axioms unit_width_strict
end ATG.Geo
