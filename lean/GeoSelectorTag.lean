import GeoExtract
import GeoMenuSize

/-! Keep all selector words in the global tag. Only the branch
histogram requires rounding down to a power of two. -/
namespace ATG.Geo
open Finset

/-- Appending the selector to a tag of size d costs exactly j*n
additional bits and preserves the branch permutations. -/
theorem selector_tag {A : Type} [Fintype A] {n d : ℕ}
    (j : ℕ) (t : A → ℕ) (w : Fin n → A)
    (e : Fin (2^d) ↪ (Fin n → Fin (2^0) × A))
    (ep : ∀ z, ∃ p : Equiv.Perm (Fin n), ∀ i, (e z (p i)).2 = w i) :
    ∃ E : Fin (2^(j*n+d)) ↪ (Fin n → Fin (2^j) × A),
      (∀ z, ∃ p : Equiv.Perm (Fin n), ∀ i, (E z (p i)).2 = w i) ∧
      (∑ i, loads t w (j*n+d) i) ≤ (j + Fintype.card A + ∑ a, t a)*n := by
  let split : Fin (2^(j*n+d)) ≃ (Fin n → Fin (2^j)) × Fin (2^d) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_fin,Fintype.card_fin,pow_add,pow_mul])
  let E (z : Fin (2^(j*n+d))) (i : Fin n) := ((split z).1 i,(e (split z).2 i).2)
  have inj : Function.Injective E := by
    intro u v h
    apply split.injective
    refine Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i)) (e.injective ?_)
    haveI : Subsingleton (Fin (2^0)) := by rw [pow_zero]; infer_instance
    funext i
    have eq := congrArg Prod.snd (congrFun h i)
    exact Prod.ext (Subsingleton.elim _ _) eq
  refine ⟨⟨E,inj⟩,fun z => ep (split z).2,?_⟩
  rw [Fintype.sum_option]
  have le := loads_bound t w e
  simp only [Fintype.card_prod,Fintype.card_fin,pow_zero,one_mul] at le
  rw [add_assoc j,add_mul j]
  change j*n + d + ∑ i, t (w i) ≤ _
  rw [add_assoc]
  exact Nat.add_le_add_left le _

#print axioms selector_tag
end ATG.Geo
