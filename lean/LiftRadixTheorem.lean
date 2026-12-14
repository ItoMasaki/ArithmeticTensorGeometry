import LiftRadixRate

/-! Finite coordinate theorem. The contraction data are exact; neither
digit arrays, rounded comparisons nor recursive identities are inputs. -/
noncomputable section
namespace ATG.Radix
open Finset Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

def gain (D H W n : ℕ) (hi : ℤ) (cap : ℝ) :=
  (D : ℝ)^hi * cap * (W * (n * ((D : ℝ)^H)^n))

theorem fromContractions (hd : 2 ≤ D) (L C g : ℕ) :
    let F := L + C + 3*(g+1)
    let n := Fintype.card ι
    ∀ᶠ b : ℕ in atTop, ∀ {I T J : Type} [Fintype J] (A N : I → ℝ) (Z : I → ℤ)
      (r h M cut H W : ℕ) (d u : ℤ) (s : Finset I)
      (ν : ℝ) (_ : 0 ≤ ν) (_ : ν ≤ 1),
      (∀ i, (Z i : ℝ) = A i + N i) →
      (∀ i, ∃ v : ℤ, (D : ℝ)^h * A i = v) →
      (∀ i, |N i| ≤ ν) → s.card ≤ b → b ≤ g*r →
      ∀ (x : T → ℝ) (w : Finset I → Finset I → J → ℤ)
        (idx : Finset I → Finset I → J → ι → T),
      (∀ t, |x t| ≤ (D : ℝ)^H) → (∀ t q, (∑ j, |w t q j|) ≤ W) →
      (∀ t q, (∏ i ∈ t, -A i) * ∏ i ∈ q, A i = contract (w t q) (idx t q) x) →
      let B := limits D M cut g (n*(F*b)) (n*H) (1+W*(D : ℝ)^n) d u N
      gain D H W n B.hi B.cap ≤ (D : ℝ)^(L*b) →
      (D : ℝ)^(M+h*(r-1))*B.cap*ν^(cut+1) ≤ ((D : ℝ)^((C+3*(g+1))*b))⁻¹ →
      B.Cert ((D : ℝ)^d * u * ∏ i ∈ s, (Z i : ℝ)) (((D : ℝ)^(C*b))⁻¹) := by
  intro F n
  filter_upwards [linearPrecision hd L C g n] with b fit
  intro I T J _ A N Z r h M cut H W d u s ν nn unit split grid small size fuel x w idx hx hw eq B amp err
  obtain ⟨_,_,groups⟩ := buildGroups (ι := ι) (J := J) hd (F*b) x hx W
  have cert := run (P := ι → Fin (F*b)) hd A N Z b g r h M cut (n*(F*b)) (n*H)
    d u s ν (1+W*(D : ℝ)^n) (loss D H W n (F*b)) nn unit
    (le_add_of_nonneg_right (by positivity)) (by unfold loss; positivity) split grid small size
    fuel (fun t q => by
      rw [eq]
      exact ⟨(groups (w t q) (idx t q) (hw t q)).choose⟩)
  have pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have cap : 0 ≤ B.cap := by unfold B limits; dsimp; positivity
  have ok := fit (gain D H W n B.hi B.cap) _ (by unfold gain; positivity) amp err
  apply cert.mono
  rw [Fintype.card_fun,Fintype.card_fin]
  have identity : (D : ℝ)^B.hi * B.cap * loss D H W n (F*b) =
      gain D H W n B.hi B.cap * ((D : ℝ)^(F*b))⁻¹ := by unfold gain loss; ring
  change total b ((F*b)^n) g (max _ ((D : ℝ)^B.hi * B.cap * loss D H W n (F*b))) ≤ _
  rw [identity]
  exact ok

theorem dyadic {B : Budget I} {x ε : ℝ} (even : 2 ∣ B.D) (cert : B.Cert x ε) :
    ∃ (z : ℤ) (ls : List (Leaf I)), (∀ l ∈ ls, B.valid l) ∧
      |x - ((2 : ℝ)^B.M * z + (ls.map B.eval).sum)| ≤ ε := by
  obtain ⟨z,ls,valid,err⟩ := cert
  obtain ⟨q,hq⟩ := even
  refine ⟨(q : ℤ)^B.M * z,ls,valid,?_⟩
  rw [hq,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_assoc] at err
  push_cast
  exact err

#print axioms fromContractions
#print axioms dyadic
end ATG.Radix
