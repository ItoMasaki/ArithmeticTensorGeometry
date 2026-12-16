import GeoFourChoice
import GeoHilbert

/-! Sharpness for approximation by one dominated cut measure with at
most one balanced direction. This does not assert sharpness of a
TargetTest bound. -/
noncomputable section
namespace ATG.Geo
open Finset
open scoped Classical

private def edge (M : Finset (Fin 4)) (i j : Fin 4) : ℕ :=
  if i ∈ M ↔ j ∈ M then 0 else 1

private theorem edge_width (Q : Cuts (Fin 4)) (i j : Fin 4) :
    width Q.w {i,j} = ∑ M, Q.w M * (edge M i j : ℝ) := by
  refine sum_congr rfl fun M _ => ?_
  by_cases hi : i ∈ M <;> by_cases hj : j ∈ M <;> simp [Cross,edge,hi,hj]

private theorem pointwise :
    ∀ L : Finset (Fin 4), L.card = 2 → 0 ∈ L →
      (∀ M : Finset (Fin 4), (M.card = 2 → M = L ∨ Mᶜ = L) →
        edge M 0 2 + edge M 1 3 ≤ edge M 0 1 + edge M 2 3) ∨
      (∀ M : Finset (Fin 4), (M.card = 2 → M = L ∨ Mᶜ = L) →
        edge M 0 2 + edge M 1 3 ≤ edge M 0 3 + edge M 1 2) := by decide

/-- The four-point condition for cut measures using a single balanced
direction. All positive cuts use the same choice of opposite sides. -/
theorem Cuts.OneBalanced.four_point {Q : Cuts (Fin 4)} (one : Q.OneBalanced) :
    width Q.w {0,2} + width Q.w {1,3} ≤
      max (width Q.w {0,1} + width Q.w {2,3}) (width Q.w {0,3} + width Q.w {1,2}) := by
  obtain ⟨L,two,left,unique⟩ := one
  have bound (i j k l : Fin 4)
      (h : ∀ M : Finset (Fin 4), (M.card = 2 → M = L ∨ Mᶜ = L) →
        edge M 0 2 + edge M 1 3 ≤ edge M i j + edge M k l) :
      width Q.w {0,2} + width Q.w {1,3} ≤ width Q.w {i,j} + width Q.w {k,l} := by
    simp only [edge_width,← sum_add_distrib,← mul_add]
    refine sum_le_sum fun M _ => ?_
    rcases (Q.nn M).eq_or_lt with zero|pos
    · simp [← zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h M (unique M pos)) pos.le
  rcases pointwise L two left with h|h
  · exact (bound 0 1 2 3 h).trans (le_max_left _ _)
  exact (bound 0 3 1 2 h).trans (le_max_right _ _)

/-- The unit square in cyclic order. -/
def unitSquare : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0,0],!₂[1,0],!₂[1,1],!₂[0,1]]

def squareWidth (i j : Fin 4) : ℝ := hilbertWidth {i,j} (by simp) unitSquare

theorem square_widths :
    squareWidth 0 1 = 1 ∧ squareWidth 2 3 = 1 ∧ squareWidth 0 3 = 1 ∧
      squareWidth 1 2 = 1 ∧ squareWidth 0 2 = Real.sqrt 2 ∧ squareWidth 1 3 = Real.sqrt 2 := by
  obtain ⟨P,widths,pairs⟩ := hilbert_cuts unitSquare
  have eq (i j : Fin 4) : squareWidth i j = dist (unitSquare i) (unitSquare j) :=
    (widths {i,j} (by simp)).symm.trans (pairs i j)
  simp only [eq,EuclideanSpace.dist_eq,Fin.sum_univ_two,unitSquare,Matrix.cons_val,
    WithLp.equiv_symm_pi_apply]
  norm_num [Real.dist_eq]

variable {Q : Cuts (Fin 4)} (one : Q.OneBalanced)
    (dom : ∀ i j, width Q.w {i,j} ≤ squareWidth i j)
include one dom

/-- The two diagonal widths sum to at most two, even though the
Euclidean diagonal sum is twice the square root of two. -/
theorem square_sum : width Q.w {0,2} + width Q.w {1,3} ≤ 2 := by
  obtain ⟨a,b,c,d,_,_⟩ := square_widths
  refine one.four_point.trans (max_le ?_ ?_)
  · linarith only [dom 0 1,dom 2 3,a,b]
  linarith only [dom 0 3,dom 1 2,c,d]

/-- Even approximating just the sum of the diagonals needs factor √2. -/
theorem square_sum_limit {r : ℝ} (hr : 0 ≤ r)
    (h : squareWidth 0 2 + squareWidth 1 3 ≤ r * (width Q.w {0,2} + width Q.w {1,3})) :
    Real.sqrt 2 ≤ r := by
  obtain ⟨_,_,_,_,a,b⟩ := square_widths
  linarith only [a,b,h,mul_le_mul_of_nonneg_left (square_sum one dom) hr]

/-- No single dominated one-balanced measure can approximate both
diagonals with a factor strictly less than √2. -/
theorem square_limit {r : ℝ} (hr : 0 ≤ r)
    (h02 : squareWidth 0 2 ≤ r * width Q.w {0,2})
    (h13 : squareWidth 1 3 ≤ r * width Q.w {1,3}) :
    Real.sqrt 2 ≤ r := by
  apply square_sum_limit one dom hr
  rw [mul_add]
  exact add_le_add h02 h13

#print axioms Cuts.OneBalanced.four_point
#print axioms square_widths
#print axioms square_sum
#print axioms square_sum_limit
#print axioms square_limit
end ATG.Geo
