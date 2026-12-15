import GeoCut

/-! Uniform size bounds for the labels and selector extracted from
a word of a direct sum. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I A : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype A] [DecidableEq A]

theorem target_size (T : A → Finset ι) (t : A → ℕ) :
    (∀ i, Fintype.card ((target T t).axis i) ≤ 2^(∑ j, t j)) ∧
    Fintype.card (Key (target T t).axis) ≤ 2^(Fintype.card ι * ∑ j, t j) := by
  have size (i : ι) : Fintype.card ((target T t).axis i) ≤ 2^(∑ j, t j) := by
    let fill : (target T t).axis i → ((j : A) → Fin (2^t j)) :=
      fun u j => if h : i ∈ T j then u j h else ⟨0,by positivity⟩
    have inj : Function.Injective fill := by
      intro u v h
      funext j hj
      simpa only [fill,dif_pos hj] using congrFun h j
    refine (Fintype.card_le_of_injective fill inj).trans_eq ?_
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin,prod_pow_eq_pow_sum]
  refine ⟨size,?_⟩
  rw [Fintype.card_pi,mul_comm,pow_mul]
  simpa only [prod_const,card_univ] using prod_le_prod' (s := univ) (fun i _ => size i)

theorem loads_bound {n d k : ℕ} (x : I → ℕ) (w : Fin n → I)
    (e : Fin (2^d) ↪ (Fin n → Fin (2^k) × I)) :
    d + ∑ j, x (w j) ≤ (Fintype.card (Fin (2^k) × I) + ∑ i, x i)*n := by
  rw [add_mul]
  apply Nat.add_le_add
  · have count := Fintype.card_le_of_embedding e
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin] at count
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact count.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  · calc
      ∑ j, x (w j) ≤ ∑ _ : Fin n, ∑ i, x i :=
        sum_le_sum fun j _ => single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ (w j))
      _ = _ := by simp [mul_comm]

#print axioms target_size
#print axioms loads_bound
end ATG.Geo
