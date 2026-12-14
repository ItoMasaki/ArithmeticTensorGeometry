import LiftSharedTheorem
import LiftReal

/-! Exact real or complex restrictions of powers supply the signed groups.
Only one party needs the sign. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B}
    {D H b R m h : ℕ}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem signed_pick (X : Key A → ℝ) (t q : Finset (Fin b)) (dis : Disjoint t q)
    (x : Out A b) :
    signedGroup (fun _ => X) t q x = (-1 : ℝ)^t.card *
      powK X (t ∪ q).card (pick (t ∪ q) x) := by
  let f := fun i : Fin b => X (fun k => x k i)
  have eq : powK X (t ∪ q).card (pick (t ∪ q) x) = ∏ i ∈ t ∪ q, f i := by
    rw [← prod_attach (t ∪ q) f]
    change _ = ∏ i : ↥(t ∪ q), f i
    rw [← (t ∪ q).equivFin.symm.prod_comp]
    rfl
  rw [eq,prod_union dis,signedGroup,prod_neg,mul_assoc]
  rfl

def weight (B : ι → Type) [∀ i, Fintype (B i)] (m R b : ℕ) :=
  m * 2^(Fintype.card ι) * (Fintype.card (Key B)+1)^b * (R+1)^b

omit [Nonempty ι] in
theorem weight_bound {J : Type} [Fintype J] (y : Key B → ℤ) (hy : ∀ z, |y z| ≤ R)
    (size : Fintype.card J ≤ m*2^(Fintype.card ι)) {k : ℕ} (hk : k ≤ b) :
    (∑ j : J × Out B k, |∏ i, y (fun l => j.2 l i)|) ≤ (weight B m R b : ℤ) := by
  have card : Fintype.card (Out B k) = Fintype.card (Key B)^k := by
    simp only [Out,Key,Axis,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,prod_pow,prod_const,card_univ]
  have bound : Fintype.card (J × Out B k)*(R+1)^k ≤ weight B m R b := by
    rw [Fintype.card_prod,card]
    exact Nat.mul_le_mul (Nat.mul_le_mul size
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hk)))
      (Nat.pow_le_pow_right (by omega) hk)
  have step (j : J × Out B k) : |∏ i, y (fun l => j.2 l i)| ≤ ((R:ℤ)+1)^k := by
    rw [abs_prod]
    have e := prod_le_prod (s := (univ : Finset (Fin k)))
      (f := fun i => |y (fun l => j.2 l i)|) (g := fun _ => (R:ℤ)+1)
      (fun _ _ => abs_nonneg _) (fun i _ => (hy _).trans (by dsimp; omega))
    simpa using e
  refine (sum_le_sum (fun j _ => step j)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact_mod_cast bound

theorem exact_signed (X : Key A → ℝ) (t q : Finset (Fin b)) (dis : Disjoint t q)
    (y : Key B → ℤ) (grid : ∀ z, Y z = y z) (hy : ∀ z, |y z| ≤ R)
    (hd : 2 ≤ D) (hh : h ≤ H)
    (rep : Rep (power Y (t ∪ q).card)
      (powK (fun x => (X x : K)) (t ∪ q).card) m h) :
    ExactBlock Y (t ∪ q) (signedGroup (fun _ => X) t q) D H (weight B m R b) := by
  obtain ⟨J,inst,f,size,bound,eq⟩ := rep.real
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c : ι → ℝ := fun i => if i = i₀ then (-1 : ℝ)^t.card else 1
  refine ⟨J,inst,fun i j x z => c i * f i j x z,
    fun z => ∏ i, y (fun l => z l i),?_,weight_bound y hy size (by simpa using card_le_univ (t ∪ q)),?_,?_⟩
  · intro z
    simp [power,grid]
  · intro i j x z
    have hc : |c i| = 1 := by simp [c,apply_ite abs]
    rw [abs_mul,hc,one_mul]
    exact (bound _ _ _ _).trans ((pow_le_pow_right₀ (by norm_num) hh).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _))
  · intro x
    rw [signed_pick X t q dis]
    have e : runReal f (power Y (t ∪ q).card) (pick (t ∪ q) x) =
        powK X (t ∪ q).card (pick (t ∪ q) x) := by
      rw [eq]
      simp only [powK,← RCLike.ofReal_prod,RCLike.ofReal_re]
    rw [← e,runK,runReal,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib,mul_assoc]
    have hc : ∏ i, c i = (-1 : ℝ)^t.card := by simp [c]
    rw [hc]

#print axioms exact_signed
end ATG.Shared
