import SmallKernel
import SmallSpan

/-! An integer product contraction commutes with passage to the reals.
On a tensor of height zero each summand is an integer of magnitude at most one. -/
namespace ATG.Slices
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

def intContract (X : Tensor A) (v : ∀ i, A i → ℤ) : ℚ :=
  contract X (fun i a => (v i a : ℚ))

theorem intContract_real (X : Tensor A) (v : ∀ i, A i → ℤ) :
    (intContract X v : ℝ) = contract (fun x => (X x : ℝ)) (fun i a => (v i a : ℝ)) := by
  simp only [intContract,contract,Rat.cast_sum,Rat.cast_mul,Rat.cast_prod,Rat.cast_intCast]

theorem intContract_bound {X : Tensor A} (hx : ∀ x, Height 0 (X x))
    {v : ∀ i, A i → ℤ} (hv : ∀ i, Ternary (v i)) :
    ∃ k : ℤ, intContract X v = k ∧ |k| ≤ (Fintype.card (Key A) : ℤ) := by
  have term (x : Key A) : Height 0 ((∏ i, (v i (x i) : ℚ)) * X x) := by
    simpa using (Height.prod fun i => (hv i).height (x i)).mul (hx x)
  choose z hz using fun x => (term x).2
  simp only [pow_zero,mul_one] at hz
  refine ⟨∑ x, z x,?_,?_⟩
  · simp only [intContract,contract,Int.cast_sum,hz]
  · calc
      _ ≤ ∑ x, |z x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Key A, (1 : ℤ) := by
        refine sum_le_sum fun x _ => ?_
        have h := (term x).1
        rw [hz,pow_zero] at h
        exact_mod_cast h
      _ = _ := by simp

#print axioms intContract_real
#print axioms intContract_bound
end ATG.Slices
