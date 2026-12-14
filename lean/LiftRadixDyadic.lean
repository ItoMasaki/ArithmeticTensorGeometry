import LiftRadixCount

/-! The mixed high/low coordinate theorem, including all branches. -/
noncomputable section
namespace ATG.Radix
open Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

theorem mixed_dyadic (hd : 2 ≤ D) (even : 2 ∣ D) (L C g a H₀ : ℕ) (charge : 4*(H₀+1) ≤ D^a) :
    let F := L + (C+a) + 3*(g+1)
    let n := Fintype.card ι
    ∀ᶠ b : ℕ in atTop, ∀ {T J : Type} [Fintype J] (A N : Fin b → ℝ) (Z : Fin b → ℤ)
      (r h M cut H W : ℕ) (q : ℕ) (P : Fin b → ℤ)
      (ν : ℝ) (_ : 0 ≤ ν) (_ : ν ≤ 1),
      (∀ i, (Z i : ℝ) = A i + N i) →
      (∀ i, ∃ v : ℤ, (D : ℝ)^h * A i = v) →
      (∀ i, |N i| ≤ ν) → 0 < q → M ≤ H₀*b → b ≤ g*r →
      ∀ (x : T → ℝ) (w : Finset (Fin b) → Finset (Fin b) → J → ℤ)
        (idx : Finset (Fin b) → Finset (Fin b) → J → ι → T),
      (∀ t, |x t| ≤ (D : ℝ)^H) → (∀ t q, (∑ j, |w t q j|) ≤ W) →
      (∀ t q, (∏ i ∈ t, -A i) * ∏ i ∈ q, A i = contract (w t q) (idx t q) x) →
      let U := 1+W*(D : ℝ)^n
      let B : Budget (Fin b) := ⟨D,M,cut, -((g+1 : ℕ) : ℤ)*(n*(F*b) : ℕ),
        (M : ℤ)+((g+1 : ℕ) : ℤ)*(n*H : ℕ), (D : ℝ)^b * U^(g+1),N⟩
      gain D H W n B.hi B.cap ≤ (D : ℝ)^(L*b) →
      (D : ℝ)^(M+h*(r-1))*B.cap*ν^(cut+1) ≤ ((D : ℝ)^((C+a+3*(g+1))*b))⁻¹ →
      ∃ (z : ℤ) (ls : List (Leaf (Fin b))), (∀ l ∈ ls, B.valid l) ∧
        |(∏ i, ((Z i : ℝ) + (D : ℝ)^q * P i)) -
          ((2 : ℝ)^M * z + (ls.map B.eval).sum)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  intro F n
  filter_upwards [mixed (ι := ι) hd L (C+a) g] with b plan
  intro T J _ A N Z r h M cut H W q P ν nn unit split grid small hq hm fuel x w idx hx hw eq U B amp err
  have cert := plan A N Z r h M cut H W q P ν nn unit split grid small
    (by simp) fuel x w idx hx hw eq amp err
  exact dyadic (B := B) even (cert.mono (final_error hd hq hm charge))

#print axioms mixed_dyadic
end ATG.Radix
