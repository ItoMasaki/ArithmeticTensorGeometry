import LiftTailMass

/-! Tensor powers multiply the logarithmic dimension and supply rates by
the block length. The extra unit in the target dimension is charged once. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

private theorem axis_size (n : ℕ) :
    Fintype.card (Key (Axis A n)) = Fintype.card (Key A)^n := by
  simp only [Key,Axis,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,prod_pow,
    prod_const,card_univ]

theorem axis_card {d n : ℕ} (card : Fintype.card (Key A)+1 ≤ 2^d) (hn : 0 < n) :
    Fintype.card (Key (Axis A n))+1 ≤ 2^(d*n) := by
  rw [axis_size,pow_mul]
  exact Nat.pow_lt_pow_left (show Fintype.card (Key A) < 2^d from card) hn.ne'

theorem power_supply {Y : Tensor B} {D e R : ℕ} (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y) (card : Fintype.card (Key B) ≤ D^e)
    (mass : ∀ z, |(Y z : ℝ)| ≤ (D : ℝ)^R) (n : ℕ) :
    (∃ y, power Y n y = 1) ∧ (∀ z, ∃ y : ℤ, power Y n z = y) ∧
    Fintype.card (Key (Axis B n)) ≤ D^(e*n) ∧
    ∀ z, |(power Y n z : ℝ)| ≤ (D : ℝ)^(R*n) := by
  obtain ⟨y,hy⟩ := unit
  choose a ha using integral
  refine ⟨⟨fun i _ => y i,by simp [power,hy]⟩,fun z => ?_,?_,fun z => ?_⟩
  · exact ⟨∏ j, a (fun i => z i j),by simp [power,ha]⟩
  · rw [axis_size,pow_mul]
    exact Nat.pow_le_pow_left card n
  · rw [power,Rat.cast_prod,abs_prod,pow_mul]
    have bound := prod_le_prod (s := (univ : Finset (Fin n)))
      (f := fun j => |(Y (fun i => z i j) : ℝ)|) (g := fun _ => (D:ℝ)^R)
      (fun _ _ => abs_nonneg _) (fun _ _ => mass _)
    simpa using bound

#print axioms axis_card
#print axioms power_supply
end ATG.Shared.Budgeted
