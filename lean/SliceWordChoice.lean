import SliceThree

/-! Each six-bit edge crosses exactly two singleton cuts. For a whole
word we can choose one site whose cut sees at most four bits per letter
on average. Summing the resulting costs gives the bound 48^n. -/
namespace ATG.Slices
open ATG.Geo ATG.Geo.TriangleGap Finset
open scoped Classical

private theorem edge_total (e : Fin 3) :
    (∑ i : Fin 3, if Cross {i} (edges e) then (6 : ℕ) else 0) = 12 := by
  have two : ∀ j, (edges j).card = 2 := by decide
  calc
    _ = ∑ i : Fin 3, if i ∈ edges e then (6 : ℕ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp [triangle_incident]
    _ = 12 := by rw [← sum_filter]; simp [two]

theorem triangle_choice (n : ℕ) :
    ∃ p : (Fin n → Fin 3) → Fin 3, (∀ w, Cross {p w} univ) ∧
      (∑ w : Fin n → Fin 3, ∏ j, (2^0 * 2^(if Cross {p w} (edges (w j))
        then (6 : ℕ) else 0) : ℕ)) ≤ 48^n := by
  have bound (w : Fin n → Fin 3) : ∃ i : Fin 3,
      (∑ j, if Cross {i} (edges (w j)) then (6 : ℕ) else 0) ≤ 4*n := by
    by_contra! bad
    have lt : (∑ _ : Fin 3, 4*n) <
        ∑ i : Fin 3, ∑ j, if Cross {i} (edges (w j)) then (6 : ℕ) else 0 :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => bad i
    rw [sum_comm] at lt
    simp only [edge_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at lt
    omega
  choose p le using bound
  have proper : ∀ i : Fin 3, Cross {i} univ := by unfold Cross; decide
  refine ⟨p,fun w => proper (p w),?_⟩
  calc
    _ ≤ ∑ _ : Fin n → Fin 3, (2 : ℕ)^(4*n) := by
      refine sum_le_sum fun w _ => ?_
      simp only [pow_zero,one_mul,prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by decide) (le w)
    _ = 48^n := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_id,pow_mul,← mul_pow]
      rfl

#print axioms triangle_choice
end ATG.Slices
