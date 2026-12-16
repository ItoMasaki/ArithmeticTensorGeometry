import GeoQuadDiagonal
import GeoQuadQuote
import GeoQuadConvex

/-! For a cycle with intersecting diagonals one may place the entire
loss on the less heavily used diagonal. A triple containing that
diagonal is charged half as much as the diagonal itself. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

/-- Twice the contribution to the load. The full support costs nothing
extra because the replacement tree preserves the total width. -/
def diagonalCount (D s : Finset (Fin 4)) : ℕ :=
  if s = univ ∨ ¬D ⊆ s then 0 else if s = D then 2 else 1

/-- Bits on D, plus half the bits on triples containing D. -/
def diagonalLoad (D : Finset (Fin 4)) (T : A → Finset (Fin 4)) (t : A → ℕ) : ℝ :=
  ∑ i, (t i : ℝ) * ((diagonalCount D (T i) : ℝ) / 2)

private theorem count_triple {D : Finset (Fin 4)} (diag : D = {0,2} ∨ D = {1,3}) :
    ∀ i j k : Fin 4, diagonalCount D {i,j,k} =
      (if ({i,j} : Finset (Fin 4)) = D then 1 else 0) +
      (if ({j,k} : Finset (Fin 4)) = D then 1 else 0) +
      (if ({k,i} : Finset (Fin 4)) = D then 1 else 0) := by
  rcases diag with rfl|rfl <;> decide

theorem diagonal_charge {P Q : Cuts (Fin 4)} {D : Finset (Fin 4)}
    (diag : D = {0,2} ∨ D = {1,3}) (total : width Q.w univ = width P.w univ)
    (pair : ∀ i j : Fin 4, width P.w {i,j} - width Q.w {i,j} =
      if ({i,j} : Finset (Fin 4)) = D then diagonalGap P else 0) (s : Finset (Fin 4)) :
    width P.w s - width Q.w s = diagonalGap P * ((diagonalCount D s : ℝ) / 2) := by
  by_cases full : s = univ
  · simp [full,total,diagonalCount]
  by_cases empty : s = ∅
  · simp [empty,diagonalCount,show ¬D ⊆ ∅ by rcases diag with rfl|rfl <;> decide]
  have triple : ∃ i j k : Fin 4, s = {i,j,k} := by
    have h := s.card_lt_iff_ne_univ.mpr full
    rw [Fintype.card_fin] at h
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    have : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases this with h|h|h
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      exact ⟨i,i,i,by simp⟩
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
      exact ⟨i,j,j,by simp⟩
    · obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp h
      exact ⟨i,j,k,rfl⟩
  obtain ⟨i,j,k,rfl⟩ := triple
  have loss (u v : Fin 4) : width P.w {u,v} - width Q.w {u,v} =
      diagonalGap P * (if ({u,v} : Finset (Fin 4)) = D then (1:ℝ) else 0) := by
    rw [pair]
    split <;> simp
  rw [count_triple diag]
  push_cast
  linarith only [width_triple P.w i j k,width_triple Q.w i j k,loss i j,loss j k,loss k i]

variable (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
include tight

theorem four_diagonal_quote (D : Finset (Fin 4)) (diag : D = {0,2} ∨ D = {1,3})
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤
      P.quoteSupply S x k + diagonalGap P * diagonalLoad D T t := by
  obtain ⟨Q,one,total,dom,pair⟩ := diagonal_tree P tight D diag
  rw [← sub_le_iff_le_add,diagonalLoad,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (four_dominated_quote one dom rel)
  intro i _
  rw [mul_left_comm (diagonalGap P),← mul_sub,← diagonal_charge diag total pair,sub_sub_cancel]

theorem four_crossing_quote (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k +
      diagonalGap P * min (diagonalLoad {0,2} T t) (diagonalLoad {1,3} T t) := by
  rcases le_total (diagonalLoad {0,2} T t) (diagonalLoad {1,3} T t) with h|h
  · rw [min_eq_left h]
    exact four_diagonal_quote P tight _ (.inl rfl) rel
  rw [min_eq_right h]
  exact four_diagonal_quote P tight _ (.inr rfl) rel

/-- A single diagonal may occur freely, including in triples.
The other diagonal may occur only in the full support. -/
theorem four_diagonal_target [DecidableEq I] (S : I → Finset (Fin 4))
    (D : Finset (Fin 4)) (diag : D = {0,2} ∨ D = {1,3})
    (avoid : ∀ i, D ⊆ S i → S i = univ) : P.TargetTest S := by
  intro t x k rel
  have zero : diagonalLoad D S t = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have ok : S i = univ ∨ ¬D ⊆ S i := or_iff_not_imp_right.mpr fun h => avoid i (not_not.mp h)
    simp [diagonalCount,ok]
  simpa only [zero,mul_zero,add_zero] using four_diagonal_quote P tight D diag rel

omit tight in
theorem four_hilbert_crossing_quote {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E)
    (crossing : ∃ t u : ℝ, t ∈ Set.Icc 0 1 ∧ u ∈ Set.Icc 0 1 ∧
      (1-t) • p 0 + t • p 2 = (1-u) • p 1 + u • p 3)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p +
        (dist (p 0) (p 2) + dist (p 1) (p 3) -
          max (dist (p 0) (p 1) + dist (p 2) (p 3)) (dist (p 0) (p 3) + dist (p 1) (p 2))) *
          min (diagonalLoad {0,2} T t) (diagonalLoad {1,3} T t) := by
  obtain ⟨Q,w,pairs⟩ := hilbert_cuts p
  have eq := hilbert_cycle p crossing
  simp only [← w,← pairs] at eq ⊢
  exact four_crossing_quote Q eq rel

#print axioms diagonal_charge
#print axioms four_diagonal_quote
#print axioms four_crossing_quote
#print axioms four_diagonal_target
#print axioms four_hilbert_crossing_quote
end ATG.Geo
