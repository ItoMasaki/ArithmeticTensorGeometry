import GeoHilbert
import GeoGramData

/-! The six distances fix every proper support. For a prescribed
four-site cut measure the full width is one additional scalar. -/
namespace ATG.Geo
open Finset

theorem cut_proper_widths {P Q : Cuts (Fin 4)}
    (pairs : ∀ i j, cutDistance P i j = cutDistance Q i j)
    (s : Finset (Fin 4)) (proper : s ≠ univ) : width P.w s = width Q.w s := by
  have lt := s.card_lt_iff_ne_univ.mpr proper
  rw [Fintype.card_fin] at lt
  have size : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases size with h|h|h|h
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
    exact pairs i j
  · obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp h
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    unfold cutDistance at pairs
    rw [width_triple,width_triple,pairs i j,pairs j k,pairs k i]

theorem cut_hilbert_widths_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Cuts (Fin 4)) (y : Fin 4 → E) :
    (∀ s hs, width P.w s = hilbertWidth s hs y) ↔
      (∀ i j, cutDistance P i j = dist (y i) (y j)) ∧
        width P.w univ = hilbertWidth univ univ_nonempty y := by
  obtain ⟨Q,w,d⟩ := hilbert_cuts y
  constructor
  · intro all
    refine ⟨fun i j => ?_,all _ _⟩
    exact (all {i,j} (by simp)).trans ((w _ _).symm.trans (d i j))
  · rintro ⟨pairs,total⟩ s hs
    by_cases full : s = univ
    · subst s
      exact total
    exact (cut_proper_widths (P := P) (Q := Q)
      (fun i j => (pairs i j).trans (d i j).symm) s full).trans (w s hs)

#print axioms cut_proper_widths
#print axioms cut_hilbert_widths_iff
end ATG.Geo
