import CompareFamily
import CompareRing

/-! The class of a dependent direct sum is the sum of its branch classes.
Induction on the index type peels off a branch with its own local axes. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder Raw

variable {ι K I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

private def peel (A : Option I → Type) :
    (Σ p, A p) ≃ (A none ⊕ Σ p : I, A (some p)) where
  toFun
    | ⟨none,a⟩ => .inl a
    | ⟨some p,a⟩ => .inr ⟨p,a⟩
  invFun
    | .inl a => ⟨none,a⟩
    | .inr ⟨p,a⟩ => ⟨some p,a⟩
  left_inv := by rintro ⟨_|p,a⟩ <;> rfl
  right_inv := by rintro (a|⟨p,a⟩) <;> rfl

private theorem cls_option [Fintype I] (X : Option I → Raw ι K) :
    cls (family X) = cls (X none) + cls (family (fun p => X (some p))) := by
  rw [← cls_add, cls_eq]
  apply Res.both_of_test (fun i => peel (fun p => (X p).axis i))
  intro f
  rw [test_family, test_add, test_family, Fintype.sum_option]
  rfl

private theorem cls_relabel [Fintype I] [Fintype J] (e : I ≃ J) (X : J → Raw ι K) :
    cls (family X) = cls (family (fun p => X (e p))) := by
  rw [cls_eq]
  apply Res.both_of_test (fun i =>
    (Equiv.sigmaCongrLeft (β := fun p => (X p).axis i) e).symm)
  intro f
  rw [test_family, test_family]
  exact (e.sum_comp (fun p => (X p).test (fun i x => f i ⟨p,x⟩))).symm

theorem cls_family [Fintype I] (X : I → Raw ι K) :
    cls (family X) = ∑ p, cls (X p) := by
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ V : α → Raw ι K, cls (family V) = ∑ p, cls (V p)) ?_ ?_ ?_ I X
  · intro α β _ e ih V
    letI := Fintype.ofEquiv β e.symm
    rw [cls_relabel e V, ih]
    exact e.sum_comp (fun p => cls (V p))
  · intro V
    rw [Fintype.sum_empty, ← cls_zero, cls_eq]
    apply Res.both_of_test (fun i => Equiv.equivEmpty (Σ p, (V p).axis i))
    intro f
    rw [test_family, Fintype.sum_empty, test_zero]
  · intro α _ ih V
    rw [cls_option, ih, Fintype.sum_option]

#print axioms cls_family
end ATG.Ordinary
