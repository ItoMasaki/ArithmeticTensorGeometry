import Radix

/-! Shared labels on an arbitrary cut. R is the product of the alphabets
seen on both sides. L and U are the products seen on just one side each.
The embeddings include repeated local labels, allowing zero rows and
columns corresponding to inconsistent words. -/
noncomputable section
namespace ATG.Radix.Shared
open ATG.Dyadic ATG.Modular ATG.ErrorSpectrum Finset Matrix
open scoped Classical

variable {X Y R L U : Type} (row : R × L ↪ X) (col : R × U ↪ Y)

def target : Matrix X Y ℝ := Matrix.of fun x y =>
  if ∃ i a b, row (i,a) = x ∧ col (i,b) = y then 1 else 0

theorem entry (i j : R) (a : L) (b : U) :
    target row col (row (i,a)) (col (j,b)) = if i = j then 1 else 0 := by
  simp only [target, of_apply, row.injective.eq_iff, col.injective.eq_iff, Prod.mk.injEq]
  by_cases h : i = j <;> simp [h]

variable [Fintype X] [Fintype Y] [Fintype R] [Fintype L] [Fintype U]

theorem mass : energy (target row col) = (Fintype.card (L × U) : ℝ) * Fintype.card R := by
  let f := fun p : (L × U) × R => (col (p.2,p.1.2), row (p.2,p.1.1))
  have inj : Function.Injective f := by
    rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ heq
    simp only [f, Prod.mk.injEq, col.injective.eq_iff, row.injective.eq_iff] at heq
    simp [heq.1.1,heq.1.2,heq.2.2]
  calc
    _ = ∑ p : Y × X, (target row col p.2 p.1)^2 := by simp [energy,Fintype.sum_prod_type]
    _ = ∑ _ : (L × U) × R, (1:ℝ) := by
      symm
      apply Fintype.sum_of_injective f inj
      · rintro ⟨y,x⟩ hout
        have off : ¬ ∃ i a b, row (i,a) = x ∧ col (i,b) = y := by
          rintro ⟨i,a,b,ha,hb⟩
          exact hout ⟨((a,b),i),Prod.ext hb ha⟩
        simp only [target,of_apply,if_neg off,zero_pow (by decide : 2 ≠ 0)]
      · intro p
        simp [f,entry]
    _ = _ := by simp

variable [Nonempty L] [Nonempty U]

def blocks : Blocks (target row col) (Fintype.card R) (Fintype.card (L × U)) where
  positive := Fintype.card_pos
  rows t i := row ((Fintype.equivFin R).symm i,((Fintype.equivFin (L × U)).symm t).1)
  cols t i := col ((Fintype.equivFin R).symm i,((Fintype.equivFin (L × U)).symm t).2)
  disjoint := by
    rintro ⟨a,i,j⟩ ⟨b,k,l⟩ eq
    simp only [Prod.mk.injEq, col.injective.eq_iff, row.injective.eq_iff, Equiv.apply_eq_iff_eq] at eq
    have ab := (Fintype.equivFin (L × U)).symm.injective (Prod.ext eq.2.2 eq.1.2)
    simp [ab,eq.1.1,eq.2.1]
  identity := by
    intro t
    ext i j
    simp [entry,one_apply]
  mass := mass row col

variable [Nonempty R]

theorem modular (D : ℕ) (hD : 2 ≤ D) (A H : Matrix X Y ℤ) {b q : ℕ}
    (hq : 0 < q) {ε dist : ℝ} (he : 0 ≤ ε) (ht : 0 < theta ε b q) (hd : 0 ≤ dist)
    (herr : energy (target row col - Radix.perturbed D A H b q) ≤ ε^2 * energy (target row col)) :
    theta ε b q * (logRank dist (Fintype.card R) - logRank dist (Radix.scaled D A b).rank) ≤
      dist * entropy (theta ε b q) (alpha ε) (beta b q) :=
  Radix.two_site D hD _ (blocks row col) A H Fintype.card_pos hq he ht hd herr

theorem ordinary (Z : Matrix X Y ℝ) {ε dist : ℝ} (he : 0 ≤ ε) (ht : 0 < 1-alpha ε)
    (hd : 0 ≤ dist) (herr : energy (target row col - Z) ≤ ε^2 * energy (target row col)) :
    (1-alpha ε) * (logRank dist (Fintype.card R) - logRank dist Z.rank) ≤
      dist * entropy (1-alpha ε) (alpha ε) 0 :=
  Radix.ordinary _ Z (blocks row col) Fintype.card_pos he ht hd herr

omit [Nonempty R] in
theorem integral_case (D : ℕ) (hD : 2 ≤ D) (A H : Matrix X Y ℤ) {q : ℕ} (hq : 0 < q)
    (eq : target row col = realM A + (D:ℝ)^q • realM H) :
    Fintype.card R ≤ (realM A).rank := by
  have h := Radix.robust_cut_rank D hD _ (blocks row col) A H 0 q hq 0 le_rfl zero_lt_one
    (by simp [Radix.perturbed,Radix.scaled,← eq,energy])
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have c := (le_max_right _ _).trans h
  rw [Radix.rank_scaled D hD] at c
  simp only [penalty, zero_div, add_zero, Real.log_one, sub_zero, zero_pow (by decide : 2 ≠ 0),
    one_mul, Nat.cast_zero, mul_div_cancel_right₀ _ hq'] at c
  exact_mod_cast c

#print axioms blocks
#print axioms modular
#print axioms ordinary
#print axioms integral_case
end ATG.Radix.Shared
