import Frobenius
import SliceBase

/-! A single rank ceiling on disjoint identity minors forces a lower
bound on the squared error of the entire tensor. -/
namespace ATG.Geo
open ATG.Slices ATG.ModOrder Finset
open scoped Classical

theorem four_energy {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    {H D : Type} [Fintype H] [Fintype D] [DecidableEq D] {L : Finset (Fin 4)}
    {X Z : Key A → ℝ} (u : H → D → Key A)
    (diag : ∀ h i j, X (mix L (u h i) (u h j)) = if i = j then 1 else 0)
    (inj : Function.Injective (fun z : H × D × D => mix L (u z.1 z.2.1) (u z.1 z.2.2)))
    {r : ℕ} (low : ∀ h, (Matrix.of fun i j => Z (mix L (u h i) (u h j))).rank ≤ r) :
    (Fintype.card H : ℝ) * ((Fintype.card D : ℝ) - r) ≤ mass (X - Z) := by
  let M (h : H) := Matrix.of fun i j => Z (mix L (u h i) (u h j))
  have one (h) : (Fintype.card D : ℝ) - r ≤ Dyadic.energy (1 - M h) :=
    sub_le_iff_le_add'.mpr ((Dyadic.rank_loss (M h)).trans
      (add_le_add_right (Nat.cast_le.mpr (low h)) _))
  have total := Dyadic.sum_restrict inj (fun a => ((X - Z) a)^2) (fun _ => sq_nonneg _)
  simp only [Fintype.sum_prod_type,sq] at total
  refine le_trans (b := ∑ h, Dyadic.energy (1 - M h)) ?_ (le_trans ?_ total)
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun h _ => one h)
  · refine sum_le_sum fun h _ => ?_
    rw [Dyadic.energy,sum_comm]
    simp only [M,Matrix.sub_apply,Matrix.one_apply,Matrix.of_apply,Pi.sub_apply,diag,sq,le_refl]

#print axioms four_energy
end ATG.Geo
