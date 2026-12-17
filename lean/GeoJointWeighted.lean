import GeoJointTarget

/-! Keep the actual mass of each direction in the price estimate.
A negative row can be compensated by the other six directions. -/
namespace ATG.Geo
open ATG.Partition ATG.Precision Finset
open scoped Classical

private theorem folded_width (P : Cuts (Fin 4)) (s : Finset (Fin 4)) :
    width P.w s = jointWidth cuts (fun j => quadMass P j.val) s := by
  let f (L) := if Cross L s then quadMass P L else 0
  calc
    _ = ∑ L ∈ cuts, f L := by simpa [f] using quad_width P (Equiv.refl _) s
    _ = _ := by rw [← sum_attach cuts f]; rfl

/-- The sum of the seven row surpluses, weighted by their unoriented cut
masses, bounds the price difference from below even at scale zero. -/
theorem four_weighted_surplus {B I : Type} [Fintype B] [Fintype I] [Nonempty I]
    {T : B → Finset (Fin 4)} {t : B → ℕ} {S : I → Finset (Fin 4)}
    {x : I → ℕ} {k : ℕ} {p : I → ℝ} (P : Cuts (Fin 4)) (hp : p ∈ stdSimplex ℝ I) :
    (∑ j : ↥cuts, quadMass P j.val * rowSurplus (cutPayoff cuts T t S x k) p j) ≤
      P.quoteSupply S x k - ∑ a, (t a : ℝ) * width P.w (T a) := by
  have total : ∑ j : ↥cuts, quadMass P j.val = width P.w univ := by
    rw [folded_width]
    refine sum_congr rfl fun j _ => ?_
    exact (if_pos ((classify _).mpr (.inl j.property))).symm
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|pos
  · have off (j : ↥cuts) : quadMass P j.val = 0 := by
      have le := single_le_sum (f := fun i : ↥cuts => quadMass P i.val)
        (fun i _ => quadMass_nonneg P _) (mem_univ j)
      exact le_antisymm (le.trans_eq (total.trans zero.symm)) (quadMass_nonneg _ _)
    simp [off,Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  let q (j : ↥cuts) := quadMass P j.val / width P.w univ
  have hq : q ∈ stdSimplex ℝ (↥cuts) := by
    refine ⟨fun j => div_nonneg (quadMass_nonneg P _) pos.le,?_⟩
    unfold q
    rw [← sum_div,total,div_self pos.ne']
  have scale (j : ↥cuts) : width P.w univ * q j = quadMass P j.val := mul_div_cancel₀ _ pos.ne'
  have w (s) : width P.w s = width P.w univ * jointWidth cuts q s := by
    rw [folded_width P s,jointWidth,jointWidth,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : Cross j.val s <;> simp [h,scale]
  rw [joint_margin_eq cuts hq P pos w]
  have avg := joint_average_le (cutPayoff cuts T t S x k) hq hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left avg pos.le)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_assoc,scale]

#print axioms four_weighted_surplus
end ATG.Geo
