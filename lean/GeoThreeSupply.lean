import GeoDominantMenu
import GeoSiteSelect
import GeoThreeTarget

/-! Supply monotonicity on up to three sites. Both the families of
branches and the selector sizes can change across the comparison.
The finite inequality uses a single mixed-error witness throughout. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter Real

variable {ι A I J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
    {P : Cuts ι} {T : A → Finset ι} {S : I → Finset ι}
    {t : A → ℕ} {x : I → ℕ} {j k : ℕ}

/-- For independent powers n and m the histogram loss depends only on
the number of left branches. Each selector bit adds one bit per copy
to the extracted load, even when no branch label has positive width. -/
theorem Cuts.site_supply_price [Nonempty ι] [Fintype J] {n m K b q : ℕ}
    (single : P.SingletonCuts) (hp : 0 < width P.w univ)
    (f : Maps (Axis (supply T t j).axis n) (Axis (supply S x k).axis m) J)
    (bound : Bounded K f)
    (size : ∀ i, Fintype.card (Axis (supply S x k).axis m i) ≤ 2^b)
    (acc : Accuracy q (power (supply T t j).entries n)
      (run f (power (supply S x k).entries m)))
    (tiny : Fintype.card ι * ((j + Fintype.card A + ∑ a, t a)*n) < q) :
    ((2:ℝ)^(P.quoteSupply T t j / width P.w univ))^n ≤
      (↑(2*(n+1)^Fintype.card A : ℕ) : ℝ) *
        ((↑(2*(K+b) + (j + Fintype.card A + ∑ a, t a)*n + 1 : ℕ) : ℝ) *
          ((Fintype.card J : ℝ) * ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^m)) := by
  classical
  obtain ⟨w,d,pick,sel,limit,dom⟩ := P.dominant_menu hp T t j n
  exact dom.trans (mul_le_mul_of_nonneg_left
    (Cuts.site_selected_price single hp pick sel f bound size acc limit tiny) (by positivity))

/-- The precision multiplier is fixed before the height rate K is
known. It also works for the growing product selected at each n. -/
theorem singleton_supply_quote (single : P.SingletonCuts)
    (rel : supply T t j ≤ supply S x k) :
    P.quoteSupply T t j ≤ P.quoteSupply S x k := by
  rcases (width_nonneg _ P.nn univ).eq_or_lt with zero|hp
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  obtain ⟨_,_,⟨⟨i,_,_⟩,_⟩⟩ := P.positive_cut hp
  haveI : Nonempty ι := ⟨i⟩
  let H := j + Fintype.card A + ∑ a, t a
  let B := (supply S x k).axis
  let b := ∑ i, Fintype.card (B i)
  apply (div_le_div_iff_of_pos_right hp).mp
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  apply growth_poly (by positivity) (Fintype.card A)
  intro r hr
  obtain ⟨K,tests⟩ := rel.2.2 r hr (Fintype.card ι * H + 1) (by omega)
  refine ⟨2*(K+b) + H,?_⟩
  filter_upwards [tests,eventually_gt_atTop 0] with n test hn
  obtain ⟨J,inst,f,count,bound,acc⟩ := test
  have tiny : Fintype.card ι * (H*n) < (Fintype.card ι * H + 1)*n := by
    rw [add_mul (Fintype.card ι * H) 1,one_mul,mul_assoc]
    omega
  have price := Cuts.site_supply_price single hp f bound (axis_size B n) acc tiny
  refine ⟨Fintype.card J,count,price.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)) (by positivity))⟩
  change 2*(K*n + b*n) + H*n + 1 ≤ 4*(2 + (2*(K+b) + H)*n)
  rw [add_mul (2*(K+b)) H,mul_assoc 2,add_mul K b]
  omega

theorem three_supply_quote (P : Cuts ι) (small : Fintype.card ι ≤ 3)
    (rel : supply T t j ≤ supply S x k) :
    P.quoteSupply T t j ≤ P.quoteSupply S x k :=
  singleton_supply_quote (three_singleton_cuts P small) rel

/-- The prescribed-scale supply test on arbitrary supports. -/
theorem three_supply (P : Cuts ι) (S : I → Finset ι)
    (small : Fintype.card ι ≤ 3) : P.SupplyTest S :=
  fun _ _ _ _ rel => three_supply_quote P small rel

#print axioms Cuts.site_supply_price
#print axioms singleton_supply_quote
#print axioms three_supply_quote
#print axioms three_supply
end ATG.Geo
