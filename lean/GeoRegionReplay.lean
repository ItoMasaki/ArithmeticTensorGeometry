import GeoRegionExample
import GeoRegionGrid
import GeoRegionRefine
import GeoRegionDuality

/-! The default grid in the numerical test inherits the rational
Clifford certificate. This conclusion is independent of the optimizer. -/
namespace ATG.Geo
open ATG.Partition Real

private theorem midpoint_lower {bits : ℕ} (large : 7 ≤ bits) :
    7/5 ≤ gridHeight bits (1/2) := by
  have small : 1/(2:ℝ)^bits ≤ 1/2^7 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) large)
  have ge : (141:ℝ)/100 ≤ √(8*(1/2)*(1-1/2)) := by
    apply (le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  linarith only [(gridHeight_error bits (1/2)).2,small,ge]

theorem grid_halves_refine {bits : ℕ} (large : 7 ≤ bits) (i : Fin 2) :
    ∃ j, (gridChord 2 bits i).Refines (halfChord j) := by
  have mid := midpoint_lower large
  have nn (r) : 0 ≤ gridHeight bits r := by unfold gridHeight; positivity
  fin_cases i
  · refine ⟨false,⟨0,le_rfl,zero_le_one,?_,?_⟩,⟨1,zero_le_one,le_rfl,?_,?_⟩⟩ <;>
      norm_num [halfChord,gridChord] <;> first | exact nn _ | exact mid
  · refine ⟨true,⟨0,le_rfl,zero_le_one,?_,?_⟩,⟨1,zero_le_one,le_rfl,?_,?_⟩⟩ <;>
      norm_num [halfChord,gridChord] <;> first | exact nn _ | exact mid

theorem Clifford.grid_certificate {bits : ℕ} (large : 7 ≤ bits) :
    RegionCover (gridChord 2 bits) (cutPayoff cuts Clifford.S Clifford.t Clifford.S Clifford.x 1) 4 :=
  Clifford.six_regions.refine (grid_halves_refine large)

#print axioms grid_halves_refine
#print axioms Clifford.grid_certificate
end ATG.Geo
