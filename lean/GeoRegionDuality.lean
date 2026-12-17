import GeoRegionVertices

/-! Apply the joint minimax formula to all fifteen normalized rays
of each chord. The common entropy term survives normalization. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition Finset

variable (s : RegionChord) (z : Fin 3) {I : Type} (A : ↥cuts → I → ℝ)

/-- The regional payoff matrix in the original supply branch order. -/
def regionPayoff (u : Fin 3 × Fin 5) (i : I) : ℝ :=
  regionVertex s z (fun j => A j i) u.1 u.2

private def sourceMap (j : Fin 5) : (↥cuts → ℝ) →ₗ[ℝ] ℝ where
  toFun r := regionSource r j
  map_add' r w := by
    fin_cases j <;> simp [regionSource,Matrix.cons_val]
    ring
  map_smul' x r := by
    fin_cases j <;> simp [regionSource,Matrix.cons_val]
    ring

private def rayMap (i : Fin 3) (j : Fin 5) : (↥cuts → ℝ) →ₗ[ℝ] ℝ where
  toFun r := regionRay s z r i j
  map_add' r w := by
    have add : regionSource (r + w) j = regionSource r j + regionSource w j :=
      map_add (sourceMap j) r w
    fin_cases i <;> simp [regionRay,Matrix.cons_val,add] <;> ring
  map_smul' x r := by
    have sm : regionSource (x • r) j = x • regionSource r j := map_smul (sourceMap j) x r
    fin_cases i <;> simp [regionRay,Matrix.cons_val,sm] <;> ring

variable [Fintype I]

theorem region_surplus (p : I → ℝ) (u : Fin 3 × Fin 5) :
    rowSurplus (regionPayoff s z A) p u = regionVertex s z (rowSurplus A p) u.1 u.2 := by
  let F := rayMap s z u.1 u.2
  let one : ↥cuts → ℝ := fun _ => 1
  let col (i : I) := fun j => A j i
  have pos : 0 < F one := region_ray_pos s z _ _
  have split : rowSurplus A p = entropyBits p • one + ∑ i, p i • col i := by
    funext j
    simp [rowSurplus,one,col,sum_apply]
  change entropyBits p + ∑ i, p i * (F (col i) / F one) = F (rowSurplus A p) / F one
  rw [split,map_add,map_sum,map_smul]
  simp only [map_smul,smul_eq_mul,← mul_div_assoc,← sum_div,add_div,
    mul_div_cancel_right₀ _ pos.ne']

/-- The regional certificate is exact over the convex hull of the
normalized rays for every chosen order and interval. -/
theorem region_cover_iff [Nonempty I] {D : Type} (σ : D → RegionChord) (b : ℝ) :
    RegionCover σ A b ↔ ∀ z i, ∀ q ∈ stdSimplex ℝ (Fin 3 × Fin 5),
      b ≤ jointMargin (regionPayoff (σ i) z A) q := by
  refine forall_congr' fun z => forall_congr' fun i => ?_
  rw [joint_threshold_iff]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [region_vertices_iff]
  simp only [region_surplus,Prod.forall]

#print axioms region_surplus
#print axioms region_cover_iff
end ATG.Geo
