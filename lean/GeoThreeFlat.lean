import GeoCommonOrder
import GeoThreeSupply

/-! Simultaneous flat evaluations for singleton cuts and hence for
every placement on at most three sites. The function depends on the
widths of the subsets alone, with no chosen representation by cuts. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Cuts ι} {X : Based ι} {r : ℝ}

omit [Nonempty ι] in
theorem Cuts.prescribed_nonneg (p : Prescribed (width P.w) X r) : 0 ≤ r := by
  cases p with
  | labels T t =>
    exact sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (width_nonneg _ P.nn _)
  | branches S x k =>
    rcases (width_nonneg _ P.nn univ).eq_or_lt with zero|hp
    · simp [sumPrice,Cuts.width_of_zero_total zero.symm]
    · exact Cuts.quote_nonneg (S := S) hp x k

/-- The weighted cut value agrees with product prices and bounds
supply prices from above, including at zero scale. -/
theorem Cuts.prescribed_le_value (p : Prescribed (width P.w) X r) : r ≤ P.value X := by
  cases p with
  | labels T t => exact (P.labels_value T t).symm.le
  | branches S x k =>
    rcases (width_nonneg _ P.nn univ).eq_or_lt with zero|hp
    · simpa only [sumPrice,Cuts.width_of_zero_total zero.symm,if_true,
        mul_zero,sup'_const,add_zero] using P.nonnegative (supply S x k)
    · rw [P.supply_value]
      exact add_le_add (P.branch_lower S x hp) le_rfl

theorem Cuts.ordered_prices (single : P.SingletonCuts) : OrderedPrices (width P.w) where
  nonneg := Cuts.prescribed_nonneg
  compare := by
    intro X Y r s p q rel
    cases q with
    | labels T t =>
      exact (Cuts.prescribed_le_value p).trans ((P.mono rel).trans_eq (P.labels_value T t))
    | branches S x k =>
      cases p with
      | labels U u => exact singleton_quote single rel
      | branches U u j => exact singleton_supply_quote single rel

theorem three_ordered (P : Cuts ι) (small : Fintype.card ι ≤ 3) :
    OrderedPrices (width P.w) :=
  Cuts.ordered_prices (three_singleton_cuts P small)

theorem three_common (P : Cuts ι) (small : Fintype.card ι ≤ 3) :
    CommonFlat (width P.w) (commonLower (width P.w)) :=
  (three_ordered P small).lower_flat

theorem three_extremes (P : Cuts ι) (small : Fintype.card ι ≤ 3) :
    IsLeast {H | CommonFlat (width P.w) H} (commonLower (width P.w)) ∧
    IsGreatest {H | CommonFlat (width P.w) H} (commonUpper (width P.w)) :=
  ⟨(three_ordered P small).least,(three_ordered P small).greatest⟩

/-- Choose H first. Its restriction to every menu has the same H on
all based tensors and the same prescribed scale. -/
theorem three_common_flat (P : Cuts ι) (small : Fintype.card ι ≤ 3) :
    ∃ H : Based ι → ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
      (S : J → Finset ι), ∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ),
        F.H = H ∧ F.scale = width P.w univ :=
  ⟨_,(three_common P small).simultaneous⟩

def threeFlat [Fintype I] [DecidableEq I] [Nonempty I]
    (P : Cuts ι) (small : Fintype.card ι ≤ 3) (S : I → Finset ι) :
    Flat S (fun i => width P.w (S i)) (width P.w univ) :=
  (three_common P small).toFlat S

theorem threeFlat_same {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (P : Cuts ι) (small : Fintype.card ι ≤ 3) (T : A → Finset ι) (S : I → Finset ι) :
    (threeFlat P small T).H = (threeFlat P small S).H := rfl

#print axioms Cuts.ordered_prices
#print axioms three_common
#print axioms three_extremes
#print axioms three_common_flat
#print axioms threeFlat_same
end ATG.Geo
