import SmallBound
import SmallCover
import SmallIntegral

/-! The real projection argument yields actual integer test vectors.
The hypothesis on the loss can be checked using only sizes and heights. -/
namespace ATG.Slices
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A J : ι → Type} [∀ i, Fintype (A i)]
  {X : Tensor A}

theorem survives_codim (iso : Isotropic (fun x => (X x : ℝ)))
    (pos : 0 < mass (fun x => (X x : ℝ))) (f : (i : ι) → J i → A i → ℚ)
    (loss : (∑ i, (smallCodim (f i) : ℝ) / Fintype.card (A i)) < 1) :
    ∃ v : ∀ i, A i → ℤ, (∀ i, Ternary (v i)) ∧
      (∀ i, Annihilates (f i) (v i)) ∧ intContract X v ≠ 0 := by
  by_contra! vanish
  apply (not_le_of_gt loss)
  apply generator_cover iso pos (fun i => smallVectors (f i))
  intro u hu
  choose v small ann eq using hu
  rw [← funext eq, ← intContract_real, vanish v small ann, Rat.cast_zero]

/-- Normalized sum of the explicit codimension bounds for the sites.
The heights may vary with the direction. -/
noncomputable def normalizedLoss (d r h : ι → ℕ) : ℝ :=
  ∑ i, (codimBound (d i) (r i) (h i) : ℝ) / d i

variable [∀ i, Fintype (J i)]

theorem survives_height (iso : Isotropic (fun x => (X x : ℝ)))
    (pos : 0 < mass (fun x => (X x : ℝ))) (f : (i : ι) → J i → A i → ℚ)
    (h : ι → ℕ) (hf : ∀ i j a, Height (h i) (f i j a))
    (loss : normalizedLoss (fun i => Fintype.card (A i)) (fun i => Fintype.card (J i)) h < 1) :
    ∃ v : ∀ i, A i → ℤ, (∀ i, Ternary (v i)) ∧
      (∀ i, Annihilates (f i) (v i)) ∧ intContract X v ≠ 0 := by
  apply survives_codim iso pos f
  refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) loss
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (smallCodim_le (f i) (h i) (hf i)))
    (Nat.cast_nonneg _)

theorem intContract_cancel {Y : Tensor A}
    (f : (i : ι) → J i → A i → ℚ) (g : (i : ι) → J i → Key A → ℚ)
    (hg : ∀ i j x c, g i j (Function.update x i c) = g i j x)
    (eq : ∀ x, Y x = ∑ i, ∑ j, f i j (x i) * g i j x)
    {v : ∀ i, A i → ℤ} (ann : ∀ i, Annihilates (f i) (v i)) :
    intContract Y v = 0 :=
  contract_cancel f g hg eq _ ann

#print axioms survives_codim
#print axioms survives_height
#print axioms intContract_cancel
end ATG.Slices
