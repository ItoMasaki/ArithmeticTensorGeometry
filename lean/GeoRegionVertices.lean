import GeoRegionData

/-! The five sources of singleton mass or common balanced mass give
five rays on their own and five more at each endpoint of a chord.
Normalization allows comparison with any per-unit margin. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition Finset

/-- Raising the common balanced mass by 1/4 supplies one unit. -/
def regionSource (r : ↥cuts → ℝ) : Fin 5 → ℝ :=
  ![r cut0,r cut1,r cut2,r cut3,(r cut01 + r cut02 + r cut03)/4]

/-- Evaluate the source, left endpoint and right endpoint rays in turn. -/
def regionRay (s : RegionChord) (z : Fin 3) (r : ↥cuts → ℝ) (i : Fin 3) (j : Fin 5) : ℝ :=
  ![regionSource r j,
    (1-s.l)*r (orderCuts z).1 + s.l*r (orderCuts z).2.1 + s.L*regionSource r j,
    (1-s.h)*r (orderCuts z).1 + s.h*r (orderCuts z).2.1 + s.H*regionSource r j] i

variable (s : RegionChord) (z : Fin 3) (r : ↥cuts → ℝ)

/-- Choosing the smallest of the five sources recovers the common
lower surplus in the definition of RegionRows. -/
theorem region_rows_iff :
    RegionRows s z r ↔ ∀ i j, 0 ≤ regionRay s z r i j := by
  constructor
  · rintro ⟨d,nn,⟨d0,d1,d2,d3⟩,dc,left,right⟩ i j
    have le : d ≤ regionSource r j := by
      fin_cases j
      · exact d0
      · exact d1
      · exact d2
      · exact d3
      · exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by rwa [mul_comm])
    fin_cases i
    · exact nn.trans le
    · exact left.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le s.left))
    · exact right.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le s.right))
  · intro h
    obtain ⟨j,_,least⟩ := exists_min_image univ (regionSource r) univ_nonempty
    refine ⟨regionSource r j,h 0 j,
      ⟨least 0 (mem_univ _),least 1 (mem_univ _),least 2 (mem_univ _),least 3 (mem_univ _)⟩,
      ?_,h 1 j,h 2 j⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (least 4 (mem_univ _))

theorem region_ray_pos (i : Fin 3) (j : Fin 5) : 0 < regionRay s z (fun _ => 1) i j := by
  have pos : 0 < regionSource (fun _ => 1) j := by
    fin_cases j <;> norm_num [regionSource,Matrix.cons_val]
  fin_cases i
  · exact pos
  · simpa [regionRay,Matrix.cons_val] using
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg s.left pos.le)
  · simpa [regionRay,Matrix.cons_val] using
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg s.right pos.le)

/-- Surplus per unit of width along a ray. -/
def regionVertex (i : Fin 3) (j : Fin 5) : ℝ :=
  regionRay s z r i j / regionRay s z (fun _ => 1) i j

theorem region_vertices_iff (b : ℝ) :
    RegionRows s z (fun k => r k - b) ↔ ∀ i j, b ≤ regionVertex s z r i j := by
  rw [region_rows_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have shift : regionSource (fun k => r k - b) j =
      regionSource r j - b * regionSource (fun _ => 1) j := by
    fin_cases j <;> simp [regionSource,Matrix.cons_val]
    ring
  have eq : regionRay s z (fun k => r k - b) i j =
      regionRay s z r i j - b * regionRay s z (fun _ => 1) i j := by
    fin_cases i <;> simp [regionRay,Matrix.cons_val,shift] <;> ring
  rw [eq,sub_nonneg,regionVertex,le_div_iff₀ (region_ray_pos s z i j)]

#print axioms region_rows_iff
#print axioms region_ray_pos
#print axioms region_vertices_iff
end ATG.Geo
