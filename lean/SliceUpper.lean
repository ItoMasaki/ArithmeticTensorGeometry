import SliceBase

/-! Slicing along one axis uses one term per letter on that axis.
This construction needs no restrictions on the entries. -/
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

theorem one_axis {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] {R : Type} [Semiring R] (X : Key A → R) (i : ι) :
    ∃ (J : ι → Type) (_ : ∀ j, Fintype (J j)), HasSlices X J ∧
      (∑ j, Fintype.card (J j)) = Fintype.card (A i) := by
  let J (j : ι) := {a : A j // j = i}
  have empty (j : ι) (h : j ≠ i) : IsEmpty (J j) := ⟨fun a => h a.property⟩
  refine ⟨J,fun _ => inferInstance,?_,?_⟩
  · refine ⟨fun _ a x => if x = a.val then 1 else 0,
      fun j a x => X (Function.update x j a.val),?_,?_⟩
    · intro j a x c
      simp
    · intro x
      rw [sum_eq_single i]
      · let v : J i := ⟨x i,rfl⟩
        rw [sum_eq_single v]
        · simp [v]
        · intro a _ ha
          have diff : x i ≠ a.val := fun h => ha (Subtype.ext h.symm)
          simp [diff]
        · simp
      · intro j _ hj
        letI := empty j hj
        simp
      · simp
  · rw [sum_eq_single i]
    · exact Fintype.card_congr
        (⟨Subtype.val,fun a => ⟨a,rfl⟩,fun _ => rfl,fun _ => rfl⟩ : J i ≃ A i)
    · intro j _ hj
      letI := empty j hj
      exact Fintype.card_eq_zero
    · simp

#print axioms one_axis
end ATG.Slices
