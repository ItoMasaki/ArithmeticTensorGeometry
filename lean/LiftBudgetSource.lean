import LiftBudgetPlane
import LiftSharedCopies

noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B}
    {D b R l k : ℕ}

theorem signed_source (X : Key A → ℝ) (t q : Finset (Fin b)) (dis : Disjoint t q)
    (y : Key B → ℤ) (grid : ∀ z, Y z = y z) (hy : ∀ z, |y z| ≤ R)
    (hd : 2 ≤ D) 
    (rep : Rep (power Y (t ∪ q).card)
      (powK (fun x => (X x : K)) (t ∪ q).card) (2^(l+(t ∪ q).card)) (k*((t ∪ q).card+1))) :
    Source Y (t ∪ q) (signedGroup (fun _ => X) t q) D (k*(b+1)) (weight B (2^(l+b)) R b)
      (l + Fintype.card ι) k := by
  obtain ⟨J,inst,f,size,bound,eq⟩ := rep.real
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let c : ι → ℝ := fun i => if i = i₀ then (-1 : ℝ)^t.card else 1
  have len : (t ∪ q).card ≤ b := by simpa using card_le_univ (t ∪ q)
  have cf : Fintype.card J ≤ 2^(l+Fintype.card ι+(t ∪ q).card) := by
    rw [← pow_add,add_right_comm] at size
    exact size
  have wide := size.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left len l)))
  have mag (i j x z) : |c i * f i j x z| ≤ (D : ℝ)^(k*((t ∪ q).card+1)) := by
    have hc : |c i| = 1 := by simp [c,apply_ite abs]
    rw [abs_mul,hc,one_mul]
    exact (bound _ _ _ _).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)
  refine ⟨J,inst,fun i j x z => c i * f i j x z,
    fun z => ∏ i, y (fun l => z l i),cf,mag,?_,weight_bound y hy wide len,?_,?_⟩
  · intro z
    simp [power,grid]
  · intro i j x z
    exact (mag i j x z).trans (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ D by omega)) (Nat.mul_le_mul_left k (by omega)))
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


variable [∀ i, Fintype (A i)]

theorem from_copies (hd : 2 ≤ D) (X : Key A → ℝ)
    (copies : ConstantCopies Y (fun x => (X x : K)))
    (y : Key B → ℤ) (grid : ∀ z, Y z = y z) (hy : ∀ z, |y z| ≤ R) :
    ∃ l k : ℕ, ∀ b : ℕ,
      let H := k*(b+1)
      let W := weight B (2^(l+b)) R b
      1 ≤ W ∧ (∀ t q x, |signedGroup (b := b) (fun _ => X) t q x| ≤ (D : ℝ)^H) ∧
      ∀ t q : Finset (Fin b), Disjoint t q →
        Source Y (t ∪ q) (signedGroup (fun _ => X) t q) D H W (l+Fintype.card ι) k := by
  obtain ⟨l,k,hp⟩ := copies.bounded
  obtain ⟨M,hM⟩ := (Set.finite_range (fun x => |X x|)).bddAbove
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt M (show (1 : ℝ) < D by
    exact_mod_cast (show 1 < D by omega))
  refine ⟨l,k+j*2,fun b => ?_⟩
  intro H W
  refine ⟨?_,?_,?_⟩
  · change 0 < W
    unfold W weight
    positivity
  · exact group_bound hd (fun x => (hM (Set.mem_range_self x)).trans hj.le)
      (by unfold H; nlinarith)
  · intro t q dis
    exact signed_source X t q dis y grid hy hd
      ((hp _).mono le_rfl (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

#print axioms from_copies
end ATG.Shared.Budgeted
