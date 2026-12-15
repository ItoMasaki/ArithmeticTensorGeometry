import SmallCancel
import SliceAction

/-! Reconstruct each entry of a tensor in the common kernel by
contracting it with rows of the complementary matrices. -/
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

private theorem kernel_row (i : ι) (P : Matrix (A i) (A i) ℝ)
    (Z : Key A → ℝ) (hZ : act i P Z = 0) (a : A i) (u : ∀ i, A i → ℝ) :
    contract Z (Function.update u i (P a)) = 0 := by
  apply contract_zero_axis _ _ i
  intro x
  have zero := congrFun hZ (Function.update x i a)
  simpa only [act,Function.update_self,Function.update_idem,Pi.zero_apply] using zero

theorem kernel_rebuild (P : ∀ i, Matrix (A i) (A i) ℝ)
    (Z : Key A → ℝ) (hZ : ∀ i, act i (P i) Z = 0) (y : Key A) :
    contract Z (fun i b => (if y i = b then 1 else 0) - P i (y i) b) = Z y := by
  let v (s : Finset ι) (i : ι) (b : A i) : ℝ :=
    (if y i = b then 1 else 0) - (if i ∈ s then P i (y i) b else 0)
  suffices ∀ s, contract Z (v s) = Z y by simpa [v] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [contract, sum_eq_single y]
    · simp [v]
    · intro x _ hxy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hxy)
      rw [prod_eq_zero (mem_univ i) (by simp [v,hi]),zero_mul]
    · simp
  | @insert i s hi ih =>
    have eq : v (insert i s) = Function.update (v s) i (v s i - P i (y i)) := by
      funext j b
      by_cases hj : j = i
      · subst j; simp [v,hi]
      · simp [v,hj]
    have zero := kernel_row i (P i) Z (hZ i) (y i) (v s)
    have orig : contract Z (Function.update (v s) i (v s i)) = Z y := by simpa using ih
    rw [eq,contract_update]
    rw [contract_update] at zero orig
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,orig,zero,sub_zero]

#print axioms kernel_rebuild
end ATG.Slices
