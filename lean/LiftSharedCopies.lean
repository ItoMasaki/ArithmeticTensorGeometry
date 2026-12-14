import LiftSharedPowers
import LiftRepeat

/-! The input to the ordinary comparison already provides all powers.
Build the subset maps uniformly in the choice of subsets and keys. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D R : ℕ}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [∀ i, Fintype (A i)] in
theorem group_bound {b k H : ℕ} (hd : 2 ≤ D) {X : Key A → ℝ}
    (hx : ∀ x, |X x| ≤ (D : ℝ)^k) (hh : k*(b+b) ≤ H)
    (t q : Finset (Fin b)) (x : Out A b) :
    |signedGroup (fun _ => X) t q x| ≤ (D : ℝ)^H := by
  have bound (s : Finset (Fin b)) :
      |∏ i ∈ s, atKey (fun _ => X) x i| ≤ (D : ℝ)^(k*b) := by
    rw [abs_prod,pow_mul]
    have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have card : s.card ≤ b := by simpa using card_le_univ s
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ one) card)
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hx _
  rw [signedGroup,prod_neg,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (mul_le_mul (bound t) (bound q) (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add,← mul_add]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ D by omega)) hh

theorem from_copies (hd : 2 ≤ D) (X : Key A → ℝ)
    (copies : ConstantCopies Y (fun x => (X x : K)))
    (y : Key B → ℤ) (grid : ∀ z, Y z = y z) (hy : ∀ z, |y z| ≤ R) :
    ∃ l k : ℕ, ∀ b : ℕ,
      let H := k*(b+1)
      let W := weight B (2^(l+b)) R b
      1 ≤ W ∧ (∀ t q x, |signedGroup (b := b) (fun _ => X) t q x| ≤ (D : ℝ)^H) ∧
      ∀ t q : Finset (Fin b), Disjoint t q →
        ExactBlock Y (t ∪ q) (signedGroup (fun _ => X) t q) D H W := by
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
    have size : (t ∪ q).card ≤ b := by simpa using card_le_univ (t ∪ q)
    have height := (Nat.mul_le_mul_left k (Nat.add_le_add_right size 1)).trans
      (Nat.mul_le_mul_right (b+1) (Nat.le_add_right k (j*2)))
    exact exact_signed X t q dis y grid hy hd height
      ((hp _).mono (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left size l)) le_rfl)

#print axioms from_copies
end ATG.Shared
