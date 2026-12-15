import SmallKernel

/-! Extract a basis directly from the ternary generators, keeping
each of its representatives integral and of height zero. -/
namespace ATG.Slices
open Module Submodule

theorem small_basis {D J : Type} [Fintype D] (f : J → D → ℚ) :
    ∃ v : Fin (Fintype.card D - smallCodim f) → D → ℤ,
      (∀ i, Ternary (v i) ∧ Annihilates f (v i)) ∧
      LinearIndependent ℝ (fun i a => (v i a : ℝ)) ∧
      span ℝ (Set.range (fun i a => (v i a : ℝ))) = smallSpan f := by
  classical
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent ℝ (smallVectors f)
  letI := li.finite
  letI := Fintype.ofFinite s
  have card : Fintype.card s = Fintype.card D - smallCodim f := by
    rw [← finrank_span_eq_card li, Subtype.range_coe, sp, ← smallCodim_add f,
      Nat.add_sub_cancel_left]
    rfl
  let e := (Fintype.equivFinOfCardEq card).symm
  choose v hv ha he using fun i => sub (e i).property
  have eq : (fun i a => (v i a : ℝ)) = Subtype.val ∘ e := funext he
  refine ⟨v,fun i => ⟨hv i,ha i⟩,?_⟩
  rw [eq, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨li.comp e e.injective,sp⟩

#print axioms small_basis
end ATG.Slices
