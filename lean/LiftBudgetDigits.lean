import LiftBudgetLeading
import LiftSharedPlane

noncomputable section
namespace ATG.Shared.Leading
open Finset ATG.Radix

variable {D H m W : ℕ} {ι J T : Type} [Fintype ι] [Fintype J] [DecidableEq ι]

theorem rounded (hd : 2 ≤ D) (m : ℕ) {k : ℕ} (x : T → ℝ) (hx : ∀ t, |x t| ≤ (D : ℝ)^H)
    (small : ∀ t, |x t| ≤ (D : ℝ)^k) :
    ∃ a : T → Fin m → ℤ, (∀ t i, |a t i| ≤ D) ∧
      (∀ (w : J → ℤ) (idx : J → ι → T) (p : ι → Fin m),
        plane w idx a p ≠ 0 → exponent H p ≤ (Fintype.card ι : ℤ)*k) ∧
      ∀ (w : J → ℤ) (idx : J → ι → T),
        |contract w idx x - ∑ p : ι → Fin m,
          (D : ℝ)^exponent H p * (plane w idx a p : ℝ)| ≤
          (∑ j, |(w j : ℝ)|) * (Fintype.card ι * ((D : ℝ)^H)^Fintype.card ι *
            ((D : ℝ)^m)⁻¹) := by
  choose a ha lower hb he using fun t => signed hd H m (x t) (hx t)
  refine ⟨a,ha,?_,fun w idx => ?_⟩
  · intro w idx p nz
    have hd' : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
    have ex : ∃ j, ∀ i, a (idx j i) (p i) ≠ 0 := by
      by_contra! bad
      apply nz
      refine sum_eq_zero fun j _ => ?_
      obtain ⟨i,hi⟩ := bad j
      rw [prod_eq_zero (mem_univ i) hi,mul_zero]
    obtain ⟨j,hj⟩ := ex
    have bound (i : ι) : (H : ℤ) - ((p i).val+1 : ℕ) ≤ (k : ℤ) := by
      apply (zpow_le_zpow_iff_right₀ hd').mp
      rw [zpow_sub₀ (lt_trans zero_lt_one hd').ne',zpow_natCast _ k,zpow_natCast _ (_+1)]
      exact (lower _ _ (hj i)).trans (small _)
    simpa [exponent] using sum_le_sum (s := univ) (fun i _ => bound i)
  rw [← expand hd]
  unfold contract
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← card_univ]
  exact product_error _ _ _ (by positivity) (fun i => hx _)
    (fun i => (hb _).trans (hx _)) (fun i => by simpa [div_eq_mul_inv] using he (idx j i))


theorem groups (hd : 2 ≤ D) (m : ℕ) {k : ℕ} (x : T → ℝ)
    (hx : ∀ t, |x t| ≤ (D : ℝ)^H) (small : ∀ t, |x t| ≤ (D : ℝ)^k) (W : ℕ) :
    ∃ a : T → Fin m → ℤ, (∀ t i, |a t i| ≤ D) ∧
    ∀ (w : J → ℤ) (idx : J → ι → T), (∑ j, |w j|) ≤ W →
      PlaneOK ι D H W m (contract w idx x) (plane w idx a) ∧
      ∀ p, plane w idx a p ≠ 0 → exponent H p ≤ (Fintype.card ι : ℤ)*k := by
  obtain ⟨a,ha,live,he⟩ := rounded (ι := ι) (J := J) hd m x hx small
  refine ⟨a,ha,fun w idx hw => ⟨?_,live w idx⟩⟩
  refine ⟨⟨exponent H,plane w idx a,?_,?_,?_⟩,rfl,rfl⟩
  · intro p
    simpa using exponent_bounds H p
  · intro p
    have h := (plane_bound w idx a ha p).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))
    apply le_add_of_nonneg_of_le zero_le_one
    exact_mod_cast h
  · have h : ∑ j, |(w j : ℝ)| ≤ W := by exact_mod_cast hw
    exact (he w idx).trans (mul_le_mul_of_nonneg_right h (by positivity))

#print axioms groups
end ATG.Shared.Leading
