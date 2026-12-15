import SliceBase
import ModExact

/-! The Gram entry of a tensor power is a product of Gram entries.
Each factor sees just its own letter of the updated row. -/
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

theorem mass_power (X : Tensor A) (n : ℕ) :
    mass (fun x => (power X n x : ℝ)) = mass (fun x => (X x : ℝ)) ^ n := by
  have prod (r : ℝ) : r ^ n = ∏ _ : Fin n, r := by simp
  rw [prod,mass,mass,Fintype.prod_sum]
  apply Fintype.sum_equiv (transposeKeys A n)
  intro x
  rw [power,Rat.cast_prod,prod_mul_distrib]
  rfl

theorem gram_power {X : Tensor A} (hX : Isotropic (fun x => (X x : ℝ)))
    (pos : 0 < mass (fun x => (X x : ℝ))) (n : ℕ) :
    Isotropic (fun x => (power X n x : ℝ)) ∧ 0 < mass (fun x => (power X n x : ℝ)) := by
  refine ⟨?_,by rw [mass_power]; exact pow_pos pos n⟩
  intro i a b
  calc
    _ = ∏ j : Fin n, ∑ x : Key A, if x i = a j then
        (X x : ℝ) * (X (Function.update x i (b j)) : ℝ) else 0 := by
      rw [Fintype.prod_sum]
      apply Fintype.sum_equiv (transposeKeys A n)
      intro x
      by_cases hx : x i = a
      · have he (j : Fin n) : (transposeKeys A n x j) i = a j := congrFun hx j
        have upd (j : Fin n) : (fun s => Function.update x i b s j) =
            Function.update (transposeKeys A n x j) i (b j) := by
          funext s
          by_cases hs : s = i
          · subst s; simp
          · simp [hs,transposeKeys]
        simp only [if_pos hx,if_pos (he _),power,upd,Rat.cast_prod,prod_mul_distrib]
        rfl
      · obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
        rw [if_neg hx]
        exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
    _ = _ := by
      simp_rw [hX i]
      by_cases h : a = b
      · subst b
        simp [mass_power,Axis,Fintype.card_fun,div_pow]
      · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
        rw [if_neg h]
        exact prod_eq_zero (mem_univ j) (if_neg hj)

#print axioms mass_power
#print axioms gram_power
end ATG.Slices
