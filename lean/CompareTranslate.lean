import CompareRawAdd
import LiftRepeat

/-! Block-sum restrictions on ordinary coordinate tensors provide
the bounded copy certificates needed to start diagonal lifting. -/
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision ATG.Lift Finset

variable {ι : Type} {A B : ι → Type} [∀ i, Fintype (B i)]

theorem cast_pow (K : Type) [RCLike K] (Y : Tensor B) (n : ℕ) :
    Raw.ofData (fun u => (power Y n u : K)) =
      (Raw.ofData (fun u => (Y u : K))).tensorPow n := by
  have eq : (fun u => (power Y n u : K)) =
      powK (fun u => (Y u : K)) n := by
    funext u
    rw [power, Rat.cast_prod]
    rfl
  exact congrArg Raw.ofData eq

#print axioms cast_pow

variable {K : Type} [RCLike K] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {Z : Data K A} {Y : Tensor B}

/-- The copy index labels the same direct-sum branch at each site. -/
theorem to_copies {C : ℕ}
    (h : ∀ n : ℕ, 0 < n → Raw.Res ((Raw.ofData Z).tensorPow n)
      (((Raw.ofData (fun u => (Y u : K))).tensorPow n).copies (Fin C))) :
    ConstantCopies Y Z := by
  refine ⟨C,fun n hn => ?_⟩
  have step := h n hn
  rw [← cast_pow K Y] at step
  obtain ⟨f,hf⟩ := step
  refine ⟨Fin C,inferInstance,fun i j x y => f i x (j,y),by simp,?_⟩
  funext x
  have hx := hf x
  rw [Raw.test_copies] at hx
  refine Eq.trans ?_ hx.symm
  unfold runK Raw.test
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  exact mul_comm _ _

#print axioms to_copies
end ATG.Ordinary
