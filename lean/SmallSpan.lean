import SliceBase

/-! Vanishing of all product contractions on the generators extends
to their real spans, one site at a time. -/
namespace ATG.Slices
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

def contract {R : Type} [CommSemiring R] (X : Key A → R) (u : ∀ i, A i → R) : R :=
  ∑ x, (∏ i, u i (x i)) * X x

theorem contract_update {R : Type} [CommSemiring R] (X : Key A → R)
    (u : ∀ i, A i → R) (i : ι) (v : A i → R) :
    contract X (Function.update u i v) =
      ∑ x, v (x i) * (∏ j ∈ univ.erase i, u j (x j)) * X x := by
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  refine congrArg (fun z => v (x i) * z * X x) (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem contract_span (X : Key A → ℝ) (S : ∀ i, Set (A i → ℝ))
    (zero : ∀ u : ∀ i, A i → ℝ, (∀ i, u i ∈ S i) → contract X u = 0)
    (u : ∀ i, A i → ℝ) (hu : ∀ i, u i ∈ Submodule.span ℝ (S i)) :
    contract X u = 0 := by
  suffices step : ∀ (s : Finset ι) (w : ∀ i, A i → ℝ),
      (∀ i ∈ s, w i ∈ Submodule.span ℝ (S i)) →
      (∀ i ∉ s, w i ∈ S i) → contract X w = 0 from
    step univ u (fun i _ => hu i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun w _ hw => zero w fun i => hw i (by simp)
  | @insert i s hi ih =>
    intro w inside outside
    have span : w i ∈ Submodule.span ℝ (S i) := inside i (mem_insert_self _ _)
    suffices contract X (Function.update w i (w i)) = 0 by simpa using this
    refine Submodule.span_induction (p := fun v _ => contract X (Function.update w i v) = 0)
      ?_ ?_ ?_ ?_ span
    · intro v hv
      apply ih
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hji]
        exact inside j (mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · subst j; simpa using hv
        · rw [Function.update_of_ne hji]
          exact outside j (by simp [hji,hj])
    · simp [contract_update]
    · intro v z _ _ hv hz
      rw [contract_update] at hv hz ⊢
      simp only [Pi.add_apply, add_mul, sum_add_distrib, hv, hz, add_zero]
    · intro a v _ hv
      rw [contract_update] at hv ⊢
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at hv ⊢
      rw [hv, mul_zero]

#print axioms contract_update
#print axioms contract_span
end ATG.Slices
