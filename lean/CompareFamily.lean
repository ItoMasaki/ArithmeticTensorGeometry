import CompareRawAdd

/-! A finite direct sum with branch-dependent local alphabets. -/
noncomputable section
namespace ATG.Ordinary.Raw
open ATG.ModOrder Finset

variable {ι K I : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype I]

def family (X : I → Raw ι K) : Raw ι K :=
  ⟨fun i => Σ p, (X p).axis i, fun _ => inferInstance, fun z =>
    ∑ p, (X p).scatter (fun _ a => Sigma.mk p a) z⟩

theorem family_entry (X : I → Raw ι K) (z : Key (family X).axis) :
    (family X).entry z = ∑ p, (X p).scatter (fun _ a => Sigma.mk p a) z := rfl

theorem test_family (X : I → Raw ι K) (f : ∀ i, (family X).axis i → K) :
    (family X).test f = ∑ p, (X p).test (fun i x => f i ⟨p,x⟩) := by
  change (∑ z : Key (family X).axis, (∑ p, (X p).scatter (fun _ a => Sigma.mk p a) z) *
    ∏ i, f i (z i)) = _
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun p _ => test_scatter (B := (family X).axis) (X p) (fun _ a => Sigma.mk p a) f)

#print axioms family_entry
#print axioms test_family
end ATG.Ordinary.Raw
