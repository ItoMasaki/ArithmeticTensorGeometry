import GeoRegionClifford
import GeoRegionTarget
import GeoRegionLimit
import GeoJointExample

/-! A strict separation from the single-distribution test. The two
halves of the ratio interval use a rational lower height 7/5 at the
midpoint. The resulting six regions certify the Clifford comparison. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition ATG.ModOrder ATG.Precision Finset

def halfChord : Bool → RegionChord
  | false => ⟨0,1/2,0,7/5,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩
  | true => ⟨1/2,1,7/5,0,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩

theorem halves_cover : CoversRatios halfChord := by
  intro r lo hi
  rcases le_total r (1/2) with left|right
  · exact ⟨false,lo,left⟩
  · exact ⟨true,right,hi⟩

/-- The full set of product inequalities still includes non-Hilbert
profiles, so a failed regional test cannot rule out a Hilbert estimate. -/
theorem threeSpoke_admissible : RegionAdmissible threeSpoke := by
  intro z _ _
  obtain ⟨a,b,c⟩ := region_order z
  simp only [a,b,c]
  exact (threeSpoke_product (regionPerm z)).le

#print axioms threeSpoke_admissible

namespace Clifford

theorem six_regions : RegionCover halfChord (cutPayoff cuts S t S x 1) 4 := by
  intro z right
  obtain ⟨p,hp,singles,common,axis,mid⟩ := biased_rows z right
  refine ⟨p,hp,37/10,by norm_num,singles,common,?_⟩
  cases right <;> simp only [halfChord,Bool.false_eq_true,↓reduceIte,sub_zero,one_mul,
    zero_mul,add_zero,zero_add,sub_self] at axis ⊢
  · exact ⟨axis,by linarith only [mid]⟩
  · exact ⟨by linarith only [mid],axis⟩

/-- The cut counterexample is excluded by the new geometric constraints. -/
theorem square_outside : ¬ RegionAdmissible square := by
  intro adm
  have improves := four_region_bound adm halves_cover six_regions
  rw [square_total] at improves
  linarith only [improves,square_gap]

/-- The comparison holds, but no single distribution works for all cuts.
Two distributions covering six regions suffice with a four-bit margin. -/
theorem region_separation :
    target S t ≤ supply S x 1 ∧
    (¬ ∃ p, JointCover (cutPayoff cuts S t S x 1) p) ∧
    ∀ P, RegionAdmissible P →
       width P.w univ * 4 ≤ P.quoteSupply S x 1 - ∑ a, (t a : ℝ) * width P.w (S a) :=
  ⟨square_comparison,square_faces_not_joint.2,
    fun _ adm => four_region_bound adm halves_cover six_regions⟩

theorem square_region_margin {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : Fin 4 → E) :
    ∑ i, (t i : ℝ) * hilbertWidth (S i) (square_nonempty i) y +
      hilbertWidth univ univ_nonempty y * 4 ≤
    sumPrice (fun i => hilbertWidth (S i) (square_nonempty i) y) x
      (hilbertWidth univ univ_nonempty y) + hilbertWidth univ univ_nonempty y := by
  simpa only [Nat.cast_one,one_mul] using
    four_hilbert_region_bound y square_nonempty square_nonempty halves_cover six_regions

#print axioms halves_cover
#print axioms six_regions
#print axioms square_outside
#print axioms region_separation
#print axioms square_region_margin
end Clifford
end ATG.Geo
