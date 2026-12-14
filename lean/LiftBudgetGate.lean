import LiftBudgetMain

/-! Match the copy inequality of Lift.Expansion for a fixed block of length n.
Only the required precision threshold below depends on the discard rate. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem copy_gate {r d n b M q H₀ a : ℕ} (hn : 24*r ≤ n)
    (card : a+1 ≤ 2^(d*n)) (hm : M ≤ H₀*b) (prec : 16*r*d*H₀ ≤ q) :
    (2^(3*b)*(a+1)^(b/(16*r*d)+M/q))^(4*r) ≤ 2^(n*b) := by
  let p := 16*r*d
  have low := Nat.mul_div_le b p
  have high : p*(M/q) ≤ b := by
    by_cases hz : H₀ = 0
    · simp [hz] at hm
      simp [hm]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H₀ by omega)
    rw [← mul_assoc,mul_comm H₀]
    exact (Nat.mul_le_mul_right _ prec).trans ((Nat.mul_div_le M q).trans hm)
  have both : p*(b/p+M/q) ≤ 2*b := by rw [mul_add]; omega
  change (2^(3*b)*(a+1)^(b/p+M/q))^(4*r) ≤ _
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card _)) _) ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_le_mul_left n both
  unfold p at *
  nlinarith only [t,Nat.mul_le_mul_right b hn]

theorem uniform_gate (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (X : Key A → ℝ) (comparison : ConstantCopies Y (fun x => (X x : K)))
    (H₀ n r d : ℕ) (hn : 24*r ≤ n) (hr : 0 < r) (hdim : 0 < d)
    (card : Fintype.card (Key A)+1 ≤ 2^(d*n)) :
    ∃ L : ℕ, ∀ C g : ℕ, ∃ Q : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (N : Key A → ℝ) (Z T : Key A → ℤ)
      (w h M q : ℕ),
      (∀ x, (Z x : ℝ) = X x + N x) →
      (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) →
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) →
      0 < q → M ≤ H₀*b → b ≤ g*w → h*(w-1) ≤ H₀*b → Q ≤ q →
      ∃ (a : ℕ) (V : Slots b g H₀ → Out A b → ℝ), a^(4*r) ≤ 2^(n*b) ∧
        (∀ j, Rep (power Y b) (V j) a (L*b)) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |powK (fun u => (Z u : ℝ) + (D : ℝ)^q * T u) b x -
            ((2 : ℝ)^M * z + ∑ j, V j x)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  obtain ⟨L,run⟩ := uniform_resources hd even unit integral X comparison H₀
  refine ⟨L,fun C g => ?_⟩
  obtain ⟨β,plan⟩ := run C g
  let p := 16*r*d
  have hp : 0 < p := by unfold p; positivity
  refine ⟨max (p*H₀) (β*p),?_⟩
  filter_upwards [plan] with b build
  intro N Z T w h M q split grid small hq hm fuel den prec
  obtain ⟨hi,lo⟩ := max_le_iff.mp prec
  have pay : β*b ≤ q*(b/p+1) := by
    have lt : b < p*(b/p+1) := (Nat.div_lt_iff_lt_mul hp).mp (by omega) |>.trans_eq (mul_comm _ _)
    exact (Nat.mul_le_mul_left β lt.le).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ lo)
  obtain ⟨V,rep,err⟩ := build N Z T w h M (b/p) q split grid small hq hm fuel den pay
  exact ⟨_,V,copy_gate hn card hm hi,rep,err⟩

#print axioms uniform_gate
end ATG.Shared.Budgeted
