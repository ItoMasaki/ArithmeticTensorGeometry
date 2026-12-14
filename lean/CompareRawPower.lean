import CompareRawMaps
import CompareRawAdd

/-! Finite block sums and grouped powers on coordinate tensors.
The equivalences here preserve both restriction directions. -/

namespace ATG.Ordinary.Raw
open ATG.ModOrder Finset

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι] {X Y : Raw ι K}

private theorem both_entry (e : ∀ i, X.axis i ≃ Y.axis i)
    (h : ∀ x, X.entry x = Y.entry (fun i => e i (x i))) : X.Res Y ∧ Y.Res X := by
  refine ⟨Res.of_equiv e h, Res.of_equiv (fun i => (e i).symm) ?_⟩
  intro y
  simpa only [Equiv.apply_symm_apply] using (h (fun i => (e i).symm (y i))).symm

private theorem both_test (e : ∀ i, X.axis i ≃ Y.axis i)
    (h : ∀ f, X.test f = Y.test (fun i y => f i ((e i).symm y))) :
    X.Res Y ∧ Y.Res X := by
  refine ⟨Res.of_test e h, Res.of_test (fun i => (e i).symm) ?_⟩
  intro g
  simpa only [Equiv.apply_symm_apply] using (h (fun i x => g i (e i x))).symm

variable (X) in
theorem tensorPow_zero : (X.tensorPow 0).Res 1 ∧ Res 1 (X.tensorPow 0) := by
  apply both_entry (fun i => Equiv.ofUnique (Fin 0 → X.axis i) Unit)
  intro x
  change (∏ j : Fin 0, X.entry (fun i => x i j)) = 1
  simp

variable (X) in
theorem tensorPow_succ (n : ℕ) :
    (X.tensorPow (n+1)).Res (X * X.tensorPow n) ∧
      (X * X.tensorPow n).Res (X.tensorPow (n+1)) := by
  apply both_entry (fun i => (Fin.consEquiv (n := n) (fun _ => X.axis i)).symm)
  intro x
  exact Fin.prod_univ_succ (fun j : Fin (n+1) => X.entry (fun i => x i j))

variable (X) in
theorem copies_zero : (X.copies (Fin 0)).Res 0 ∧ Res 0 (X.copies (Fin 0)) := by
  apply both_entry (fun i => Equiv.equivEmpty (Fin 0 × X.axis i))
  intro z
  change (∑ j : Fin 0, X.scatter (fun _ a => (j,a)) z) = 0
  simp

private def peel (J A : Type) : (Option J × A) ≃ (A ⊕ (J × A)) where
  toFun
    | (none, a) => .inl a
    | (some j, a) => .inr (j,a)
  invFun
    | .inl a => (none,a)
    | .inr (j,a) => (some j,a)
  left_inv := by rintro ⟨_|j,a⟩ <;> rfl
  right_inv := by rintro (a|⟨j,a⟩) <;> rfl

variable (X) in
theorem copies_equiv {J L : Type} [Fintype J] [Fintype L] (e : J ≃ L) :
    (X.copies J).Res (X.copies L) ∧ (X.copies L).Res (X.copies J) := by
  apply both_test (fun i => Equiv.prodCongr e (Equiv.refl (X.axis i)))
  intro f
  rw [test_copies,test_copies]
  exact (e.symm.sum_comp (fun j => X.test (fun i x => f i (j,x)))).symm

variable (X) in
theorem copies_option (J : Type) [Fintype J] :
    (X.copies (Option J)).Res (X + X.copies J) ∧ (X + X.copies J).Res (X.copies (Option J)) := by
  apply both_test (fun i => peel J (X.axis i))
  intro f
  rw [test_copies,test_add,test_copies,Fintype.sum_option]
  rfl

#print axioms tensorPow_zero
#print axioms tensorPow_succ
#print axioms copies_zero
#print axioms copies_equiv
#print axioms copies_option
end ATG.Ordinary.Raw
