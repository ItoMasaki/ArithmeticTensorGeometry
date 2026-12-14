import LiftJoin

/-! Repeat a fixed batch of exact restrictions. A finite collection of
small powers bounds the growth of all map entries, at the expense of at
most one additional copy bit per factor. -/
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {A B : ι → Type} [∀ i, Fintype (B i)]

/-- A uniform copy count before batching suffices. The hypotheses impose
no growth restriction on the coefficients as the power increases. -/
theorem uniform_batch {Y : Tensor B} {Z : Data K A}
    (exactPowers : ∃ M : ℕ, ∀ b : ℕ, ∃ h : ℕ, Rep (power Y b) (powK Z b) M h) :
    ∃ L H : ℕ, ∀ b : ℕ, Rep (power Y b) (powK Z b) (2^(L+b)) (H*(b+1)) := by
  obtain ⟨M, hM⟩ := exactPowers
  choose h rep using hM
  let L := M+1
  let H := (range (L+1)).sup h
  have hL : 0 < L := Nat.succ_pos _
  have size : M ≤ 2^L :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have bound (j : ℕ) (hj : j ≤ L) : Rep (power Y j) (powK Z j) (2^L) H :=
    (rep j).mono size (le_sup (f := h) (mem_range.mpr (Nat.lt_succ_of_le hj)))
  refine ⟨L,H,fun b => ?_⟩
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases le_or_gt b L with short | long
    · apply (bound b short).mono
      · exact Nat.pow_le_pow_right (by decide) (by omega)
      · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · have prev := ih (b-L) (by omega)
      have step := prev.mul_pow (bound L le_rfl)
      rw [Nat.sub_add_cancel long.le, ← pow_add, Nat.add_assoc L,
          Nat.sub_add_cancel long.le] at step
      apply step.mono le_rfl
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)

#print axioms uniform_batch
end ATG.Lift
