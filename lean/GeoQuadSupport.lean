import GeoQuadData

/-! Widths on four sites are controlled by the six pairs and the
full support. The factor on the smaller side is the same for every
support, including sets of three points. -/
namespace ATG.Geo
open Finset

theorem quad_width_le {P Q : Cuts (Fin 4)} (e : Equiv.Perm (Fin 4)) {r : ℝ}
    (total : r * width P.w univ ≤ width Q.w univ)
    (d01 : r * width P.w {e 0,e 1} ≤ width Q.w {e 0,e 1})
    (d23 : r * width P.w {e 2,e 3} ≤ width Q.w {e 2,e 3})
    (d02 : r * width P.w {e 0,e 2} ≤ width Q.w {e 0,e 2})
    (d13 : r * width P.w {e 1,e 3} ≤ width Q.w {e 1,e 3})
    (d03 : r * width P.w {e 0,e 3} ≤ width Q.w {e 0,e 3})
    (d12 : r * width P.w {e 1,e 2} ≤ width Q.w {e 1,e 2}) :
    ∀ s, r * width P.w s ≤ width Q.w s := by
  have pair (i j : Fin 4) : r * width P.w {i,j} ≤ width Q.w {i,j} := by
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    fin_cases a <;> fin_cases b <;> first | assumption | rw [pair_comm]; assumption | simp
  intro s
  by_cases full : s = univ
  · exact full.symm ▸ total
  have lt := s.card_lt_iff_ne_univ.mpr full
  rw [Fintype.card_fin] at lt
  have size : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases size with h|h|h|h
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
    exact pair i j
  · obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp h
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
    rw [mul_left_comm,width_triple,width_triple,mul_add,mul_add]
    exact add_le_add (add_le_add (pair i j) (pair j k)) (pair k i)

#print axioms quad_width_le
end ATG.Geo
