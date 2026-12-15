import SmallCover

/-! Keep all contractions in the chosen spans, with an explicit estimate
on the mass discarded by the simultaneous projection. The error estimate
can then be tested on disjoint minors of any further flattening. -/
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {X : Key A → ℝ}

/-- For isotropic one-site flattenings, the relative squared distance to
the projected tensor is at most the sum of normalized codimensions. -/
theorem project_near (iso : Isotropic X) (S : ∀ i, Set (A i → ℝ)) :
    ∃ u : ∀ i, A i → A i → ℝ, (∀ i a, u i a ∈ Submodule.span ℝ (S i)) ∧
      mass (X - fun x => contract X (fun i => u i (x i))) ≤
        mass X * ∑ i, (Module.finrank ℝ ((A i → ℝ) ⧸ Submodule.span ℝ (S i)) : ℝ) /
          (Fintype.card (A i) : ℝ) := by
  choose P symm idem trace ker using fun i => complement_projector (Submodule.span ℝ (S i))
  let u (i : ι) (a b : A i) : ℝ := (if a = b then 1 else 0) - P i a b
  let Y (x : Key A) := contract X (fun i => u i (x i))
  have mem (i : ι) (a : A i) : u i a ∈ Submodule.span ℝ (S i) :=
    complement_row (symm i) (idem i) (ker i) a
  have swap (i : ι) (a b : A i) : u i a b = u i b a := by
    simp only [u, symm i a b, eq_comm]
  have annihilate (i : ι) : act i (P i) Y = 0 := by
    funext x
    let row (j : ι) := u j (x j)
    have change_row (a : A i) : (fun j => u j (Function.update x i a j)) =
        Function.update row i (u i a) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h,row]
    simp only [act,Y,change_row,contract_update,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    have zero := (ker i _).mpr (mem i (y i)) (x i)
    simp only [swap i _ (y i),← mul_assoc,← sum_mul,zero,zero_mul]
  refine ⟨u,mem,?_⟩
  have cover : ∀ Z : Key A → ℝ, (∀ i ∈ univ, act i (P i) Z = 0) →
      pairing Z (X - Y) = 0 := by
    intro Z hZ
    rw [pairing_sub_right,sub_eq_zero]
    calc
      pairing Z X = ∑ y, contract Z (fun i => u i (y i)) * X y :=
        sum_congr rfl fun y _ => congrArg (· * X y)
          (kernel_rebuild P Z (fun i => hZ i (mem_univ i)) y).symm
      _ = pairing Z Y := by
        simp only [pairing,Y,contract,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp only [swap _ (y _)]
        ring
  refine (projection_cover P symm idem univ (X - Y) cover).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [act_sub,annihilate,sub_zero,mass_act P symm idem,gram_mass iso,trace]
  ring

#print axioms project_near
end ATG.Slices
