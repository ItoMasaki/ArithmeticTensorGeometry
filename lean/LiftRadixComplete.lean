import LiftRadixMixed

/-! The mixed high/low coordinate theorem, including all branches. -/
noncomputable section
namespace ATG.Radix
open Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

theorem mixed (hd : 2 ≤ D) (L C g : ℕ) :
    let F := L + C + 3*(g+1)
    let n := Fintype.card ι
    ∀ᶠ b : ℕ in atTop, ∀ {I T J : Type} [Fintype J] [Fintype I] [DecidableEq I] (A N : I → ℝ) (Z : I → ℤ)
      (r h M cut H W : ℕ) (q : ℕ) (P : I → ℤ)
      (ν : ℝ) (_ : 0 ≤ ν) (_ : ν ≤ 1),
      (∀ i, (Z i : ℝ) = A i + N i) →
      (∀ i, ∃ v : ℤ, (D : ℝ)^h * A i = v) →
      (∀ i, |N i| ≤ ν) → Fintype.card I ≤ b → b ≤ g*r →
      ∀ (x : T → ℝ) (w : Finset I → Finset I → J → ℤ)
        (idx : Finset I → Finset I → J → ι → T),
      (∀ t, |x t| ≤ (D : ℝ)^H) → (∀ t q, (∑ j, |w t q j|) ≤ W) →
      (∀ t q, (∏ i ∈ t, -A i) * ∏ i ∈ q, A i = contract (w t q) (idx t q) x) →
      let U := 1+W*(D : ℝ)^n
      let B : Budget I := ⟨D,M,cut, -((g+1 : ℕ) : ℤ)*(n*(F*b) : ℕ),
        (M : ℤ)+((g+1 : ℕ) : ℤ)*(n*H : ℕ), (D : ℝ)^b * U^(g+1),N⟩
      gain D H W n B.hi B.cap ≤ (D : ℝ)^(L*b) →
      (D : ℝ)^(M+h*(r-1))*B.cap*ν^(cut+1) ≤ ((D : ℝ)^((C+3*(g+1))*b))⁻¹ →
      B.Cert (∏ i, ((Z i : ℝ) + (D : ℝ)^q * P i))
        ((survivors I M q).card * ((D : ℝ)^(C*b))⁻¹) := by
  intro F n
  filter_upwards [fromContractions (ι := ι) hd L C g] with b plan
  intro I T J _ inst dec A N Z r h M cut H W q P ν nn unit split grid small size fuel x w idx hx hw eq U B amp err
  apply combineHigh B hd q Z P
  intro t d u count live bound
  have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have pos := lt_of_lt_of_le zero_lt_one one
  have hu : |(u : ℝ)| ≤ (D : ℝ)^b := by
    apply le_trans _ (pow_le_pow_right₀ one ((card_le_univ t).trans size))
    change |u| ≤ (D : ℤ)^t.card at bound
    exact_mod_cast bound
  let B₀ := limits D M cut g (n*(F*b)) (n*H) U d u N
  have cap : B₀.cap ≤ B.cap := mul_le_mul_of_nonneg_right hu (by unfold U; positivity)
  have hi : B₀.hi ≤ B.hi := by
    change (d : ℤ) + _ ≤ (M : ℤ) + _
    have hdM : d < M := live
    omega
  have lo : B.lo ≤ B₀.lo := by
    change -((g+1 : ℕ) : ℤ)*(n*(F*b) : ℕ) ≤ (d : ℤ) - ((g+1 : ℕ) : ℤ)*(n*(F*b) : ℕ)
    rw [neg_mul]
    omega
  have cap₀ : 0 ≤ B₀.cap := by unfold B₀ limits U; dsimp; positivity
  have upper : gain D H W n B₀.hi B₀.cap ≤ (D : ℝ)^(L*b) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (zpow_le_zpow_right₀ one hi) cap
      cap₀ (by positivity)) (by positivity)).trans amp
  have discard : (D : ℝ)^(M+h*(r-1))*B₀.cap*ν^(cut+1) ≤
      ((D : ℝ)^((C+3*(g+1))*b))⁻¹ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by positivity))
      (by positivity)).trans err
  have cert := plan A N Z r h M cut H W d u tᶜ ν nn unit split grid small
    ((card_le_univ _).trans size) fuel x w idx hx hw eq upper discard
  exact widen (B := B₀) cert rfl rfl rfl lo hi cap le_rfl

#print axioms mixed
end ATG.Radix
