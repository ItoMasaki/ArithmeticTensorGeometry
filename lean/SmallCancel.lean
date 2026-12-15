import SmallSpan

/-! A zero contraction along one coordinate kills the whole product.
For a sum of slices the vanishing coordinate may vary from term to term. -/
namespace ATG.Slices
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

theorem contract_zero_axis {R : Type} [CommSemiring R] (X : Key A → R)
    (u : ∀ i, A i → R) (i : ι)
    (zero : ∀ x, (∑ b, u i b * X (Function.update x i b)) = 0) :
    contract X u = 0 := by
  let key (b : A i) (z : (j : {j // j ≠ i}) → A j) :=
    (Equiv.piSplitAt i A).symm (b,z)
  rw [contract, ← Equiv.sum_comp (Equiv.piSplitAt i A).symm, Fintype.sum_prod_type, sum_comm]
  refine sum_eq_zero fun z _ => ?_
  cases isEmpty_or_nonempty (A i) with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    have upd (b) : Function.update (key a z) i b = key b z := by
      funext j
      by_cases hj : j = i
      · subst j; simp [key,Equiv.piSplitAt]
      · simp [key,Equiv.piSplitAt,hj]
    let c := ∏ j ∈ univ.erase i, u j (key a z j)
    refine Eq.trans ?_ (show c * (∑ b, u i b * X (Function.update (key a z) i b)) = 0 by
      rw [zero,mul_zero])
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    change (∏ j, u j (key b z j)) * X (key b z) = _
    rw [← mul_prod_erase _ _ (mem_univ i), ← upd, Function.update_self, mul_comm (u i b),
      mul_assoc]
    refine congrArg (· * _) (prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem contract_cancel {J : ι → Type} [∀ i, Fintype (J i)] {X : Tensor A}
    (f : (i : ι) → J i → A i → ℚ) (g : (i : ι) → J i → Key A → ℚ)
    (hg : ∀ i j x c, g i j (Function.update x i c) = g i j x)
    (eq : ∀ x, X x = ∑ i, ∑ j, f i j (x i) * g i j x)
    (u : ∀ i, A i → ℚ) (hu : ∀ i j, (∑ a, u i a * f i j a) = 0) :
    contract X u = 0 := by
  simp only [contract,eq,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  apply contract_zero_axis (fun x => f i j (x i) * g i j x) u i
  intro x
  simp only [Function.update_self,hg,← mul_assoc,← sum_mul,hu,zero_mul]

#print axioms contract_zero_axis
#print axioms contract_cancel
end ATG.Slices
