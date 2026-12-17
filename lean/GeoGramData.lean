import GeoWeighted
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Distance data on four labeled sites. The anchor is site zero.
No triangle inequality or distinctness assumption is needed to
form the matrix or state the realization criterion. -/
noncomputable section
namespace ATG.Geo
open Finset

structure DistanceData (D : Fin 4 → Fin 4 → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  symm : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 0

def distanceGram (D : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((D 0 i.succ)^2 + (D 0 j.succ)^2 - (D i.succ j.succ)^2) / 2

variable {D : Fin 4 → Fin 4 → ℝ}

theorem distanceGram_diag (h : DistanceData D) (i : Fin 3) :
    distanceGram D i i = D 0 i.succ ^ 2 := by
  simp only [distanceGram,Matrix.of_apply,h.diag]
  ring

theorem distanceGram_hermitian (h : DistanceData D) : (distanceGram D).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,distanceGram,Matrix.of_apply]
  rw [h.symm j.succ i.succ,add_comm]

def cutDistance (P : Cuts (Fin 4)) (i j : Fin 4) : ℝ := width P.w {i,j}

theorem cutDistance_data (P : Cuts (Fin 4)) : DistanceData (cutDistance P) := by
  refine ⟨fun i j => width_nonneg P.w P.nn _,?_,?_⟩
  · intro i j
    simp only [cutDistance,pair_comm i j]
  · intro i
    simp [cutDistance]

theorem cutDistance_triangle (P : Cuts (Fin 4)) (i j k : Fin 4) :
    cutDistance P i k ≤ cutDistance P i j + cutDistance P j k := by
  have meet : (({i,j} : Finset (Fin 4)) ∩ {j,k}).Nonempty := ⟨j,by simp⟩
  exact (width_mono P.w P.nn (show ({i,k} : Finset (Fin 4)) ⊆ {i,j} ∪ {j,k} by
    simp [insert_subset_iff])).trans (width_union_le P.w P.nn meet)

#print axioms distanceGram_diag
#print axioms distanceGram_hermitian
#print axioms cutDistance_data
#print axioms cutDistance_triangle
end ATG.Geo
