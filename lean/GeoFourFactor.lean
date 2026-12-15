import PartitionBounded
import SmallIntegral
import SmallCancel

/-! A single non-singleton direction survives the site tests. Independent
choices of test vectors on its two sides give a matrix factorization with
one bounded column for each surviving summand. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Partition ATG.Slices Finset
open scoped Classical

variable {A : Fin 4 → Type} [∀ i, Fintype (A i)] {D U V : Type} [Fintype D]
    {Y : Tensor A} {P : D → Finset (Fin 4)} {h b : ℕ}

private theorem contract_sides (L : Finset (Fin 4)) (z : Key A)
    (F G : Tensor A) (left : Reads L F) (right : Reads Lᶜ G)
    (ht : ∀ x, Height h (F x)) (size : Fintype.card (Key A) ≤ 2^b)
    (u : U → ∀ i, A i → ℤ) (v : V → ∀ i, A i → ℤ) (small : ∀ a i, Ternary (u a i)) :
    ∃ (f : U → ℚ) (g : V → ℚ), (∀ a, Height (h+b) (f a)) ∧ ∀ a c,
      intContract (fun x => F x * G x) (mix (A := fun i => A i → ℤ) L (u a) (v c)) =
        f a * g c := by
  letI : Fintype {i // i ∈ L} := Subtype.fintype (fun i => i ∈ L)
  let B := (i : {i // i ∈ L}) → A i
  let C := (i : {i // i ∉ L}) → A i
  let e : B × C ≃ Key A := (Equiv.piEquivPiSubtypeProd (· ∈ L) A).symm
  let l (x : B) := e (x,(e.symm z).2)
  let r (y : C) := e ((e.symm z).1,y)
  let p (a : U) (x : B) := ∏ i : {i // i ∈ L}, (u a i (x i) : ℚ)
  let q (c : V) (y : C) := ∏ i : {i // i ∉ L}, (v c i (y i) : ℚ)
  refine ⟨fun a => ∑ x : B, p a x * F (l x),fun c => ∑ y : C, q c y * G (r y),?_,?_⟩
  · intro a
    have inj : Function.Injective l := fun _ _ eq => congrArg Prod.fst (e.injective eq)
    apply Height.sum ((Fintype.card_le_of_injective l inj).trans size)
    intro x
    simpa only [mul_zero,zero_add] using
      (Height.prod (fun i : {i // i ∈ L} => (small a i).height (x i))).mul (ht (l x))
  · intro a c
    rw [intContract,contract,← Equiv.sum_comp e,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hf : F (e (x,y)) = F (l x) := left _ _ fun i hi => by
      simp [l,e,Equiv.piEquivPiSubtypeProd,hi]
    have hg : G (e (x,y)) = G (r y) := right _ _ fun i hi => by
      simp [r,e,Equiv.piEquivPiSubtypeProd,mem_compl.mp hi]
    rw [hf,hg,← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ L),mul_mul_mul_comm]
    congr 2
    · apply Fintype.prod_equiv (Equiv.refl _)
      intro i
      simp [e,Equiv.piEquivPiSubtypeProd,mix,i.property]
    · apply Fintype.prod_equiv (Equiv.refl _)
      intro i
      simp [e,Equiv.piEquivPiSubtypeProd,mix,i.property]

/-- The functions to annihilate are fixed before selecting the rows
and columns. Arbitrary coefficients are allowed on the second side. -/
theorem four_contract_factor (L : Finset (Fin 4))
    (ok : ∀ d, P d = L ∨ ∃ i, P d = {i}) (dec : BoundedPartition Y P h)
    (size : Fintype.card (Key A) ≤ 2^b) (ne : Nonempty (Key A)) :
    ∃ s : (i : Fin 4) → {d // P d = {i}} → A i → ℚ,
      (∀ i r a, Height h (s i r a)) ∧
      ∀ {U V : Type} (u : U → ∀ i, A i → ℤ) (v : V → ∀ i, A i → ℤ),
        (∀ a i, Ternary (u a i)) → (∀ a i, Ternary (v a i)) →
        (∀ a i, Annihilates (s i) (u a i)) → (∀ a i, Annihilates (s i) (v a i)) →
        ∃ (f : {d // P d = L} → U → ℚ) (g : {d // P d = L} → V → ℚ),
          (∀ r a, Height (h+b) (f r a)) ∧ ∀ a c,
            intContract Y (mix (A := fun i => A i → ℤ) L (u a) (v c)) =
              ∑ r, f r a * g r c := by
  obtain ⟨z⟩ := ne
  obtain ⟨_,F,G,left,right,ht,eq⟩ := dec
  let s (i : Fin 4) (d : {d // P d = {i}}) (a : A i) := F d.val (Function.update z i a)
  refine ⟨s,fun _ _ _ => ht _ _,?_⟩
  intro U V u v small _ au av
  choose f g hf fact using fun d : {d // P d = L} =>
    contract_sides L z (F d.val) (G d.val) (by simpa only [d.property] using left d.val)
      (by simpa only [d.property] using right d.val) (ht d.val) size u v small
  refine ⟨f,g,hf,?_⟩
  intro a c
  let w := mix (A := fun i => A i → ℤ) L (u a) (v c)
  have ann (i) : Annihilates (s i) (w i) := by
    by_cases hi : i ∈ L
    · simpa only [w,mix,if_pos hi] using au a i
    · simpa only [w,mix,if_neg hi] using av c i
  let term (d : D) := intContract (fun x => F d x * G d x) w
  calc
    _ = ∑ d, term d := by
      simp only [term,w,intContract,contract,eq,mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun d => P d = L) term]
      have vanish : (∑ d : {d // P d ≠ L}, term d.val) = 0 := by
        refine sum_eq_zero fun d _ => ?_
        obtain ⟨i,hi⟩ := (ok d.val).resolve_left d.property
        have F' (x : Key A) (b : A i) :
            F d.val (Function.update x i b) = s i ⟨d.val,hi⟩ b := by
          apply left
          rw [hi]
          intro j hj
          rw [mem_singleton.mp hj,Function.update_self,Function.update_self]
        have G' (x : Key A) (b : A i) : G d.val (Function.update x i b) = G d.val x := by
          apply right
          rw [hi]
          intro j hj
          exact Function.update_of_ne (by simpa using hj) _ _
        apply contract_zero_axis (fun x => F d.val x * G d.val x) (fun j t => (w j t : ℚ)) i
        intro x
        simp only [F',G',← mul_assoc,← sum_mul,ann i ⟨d.val,hi⟩,zero_mul]
      rw [vanish,add_zero]
      exact sum_congr rfl fun d _ => fact d a c

#print axioms four_contract_factor
end ATG.Geo
