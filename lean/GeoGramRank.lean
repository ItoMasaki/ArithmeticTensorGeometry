import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A positive semidefinite Gram matrix factors in exactly the dimensions
at least its rank. Use the span of the columns to remove redundant
coordinates before adding zero coordinates if requested. -/
namespace ATG.Geo
open Matrix Module
open scoped InnerProductSpace

private theorem gram_pad {d n : ℕ} (le : d ≤ n) (v : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    ∃ w : Fin 3 → EuclideanSpace ℝ (Fin n), ∀ i j, ⟪v i,v j⟫_ℝ = ⟪w i,w j⟫_ℝ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨fun i => (WithLp.equiv 2 _).symm
    (Fin.append (fun k => v i k) (fun _ : Fin m => (0 : ℝ))),?_⟩
  intro i j
  simp [PiLp.inner_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

/-- The minimum ambient dimension equals the rank, including rank zero. -/
theorem gram_factor_dim {G : Matrix (Fin 3) (Fin 3) ℝ} (h : G.PosSemidef) (n : ℕ) :
    (∃ v : Fin 3 → EuclideanSpace ℝ (Fin n), ∀ i j, G i j = ⟪v i,v j⟫_ℝ) ↔ G.rank ≤ n := by
  constructor
  · rintro ⟨v,hv⟩
    let B : Matrix (Fin n) (Fin 3) ℝ := fun k i => v i k
    have eq : G = Bᴴ * B := by
      ext i j
      simp [hv,PiLp.inner_apply,mul_apply,B,mul_comm]
    rw [eq,rank_conjTranspose_mul_self]
    exact B.rank_le_height
  intro hn
  obtain ⟨B,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  rw [rank_conjTranspose_mul_self,rank_eq_finrank_span_cols] at hn
  let W := Submodule.span ℝ (Set.range B.col)
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := W.map e.toLinearMap
  have dim : finrank ℝ V ≤ n :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective W).finrank_eq.symm.trans_le hn
  let v (i : Fin 3) : V :=
    ⟨e (B.col i),Submodule.mem_map.mpr ⟨B.col i,Submodule.subset_span (Set.mem_range_self i),rfl⟩⟩
  let E := (stdOrthonormalBasis ℝ V).repr
  obtain ⟨w,hw⟩ := gram_pad dim (fun i => E (v i))
  refine ⟨w,fun i j => ?_⟩
  rw [← hw,E.inner_map_map]
  change _ = ⟪e (B.col i),e (B.col j)⟫_ℝ
  simp [PiLp.inner_apply,mul_apply,e,col,mul_comm]

/-- For a three-by-three Gram matrix the plane suffices exactly
when the determinant vanishes, assuming positive semidefiniteness. -/
theorem gram_rank_two_iff (G : Matrix (Fin 3) (Fin 3) ℝ) :
    G.rank ≤ 2 ↔ G.det = 0 := by
  have unit : IsUnit G ↔ G.det ≠ 0 := G.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero
  constructor
  · intro lo
    by_contra ne
    rw [G.rank_of_isUnit (unit.mpr ne),Fintype.card_fin] at lo
    omega
  intro zero
  by_contra high
  have dim : finrank ℝ (LinearMap.range G.mulVecLin) = finrank ℝ (Fin 3 → ℝ) := by
    simp only [finrank_pi,Fintype.card_fin]
    change G.rank = 3
    have bound := G.rank_le_height
    omega
  have surj := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq dim)
  exact unit.mp (mulVec_surjective_iff_isUnit.mp surj) zero

#print axioms gram_factor_dim
#print axioms gram_rank_two_iff
end ATG.Geo
