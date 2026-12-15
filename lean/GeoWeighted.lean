import GeoFlat
import GeoDiversity
import GeoLine

/-! One evaluation handles all products of shared bits on a fixed
configuration. Its selector increment is the width of the full set. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

structure Cuts (ι : Type) [Fintype ι] where
  w : Finset ι → ℝ
  nn : ∀ L, 0 ≤ w L
  proper : ∀ L, ¬ Cross L univ → w L = 0

namespace Cuts
variable (P : Cuts ι)

def value (X : Based ι) : ℝ := ∑ L, P.w L * price L X

theorem mono : Monotone P.value := by
  intro X Y h
  exact sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (price_mono L h) (P.nn L)

omit [Nonempty ι] in
theorem nonnegative (X : Based ι) : 0 ≤ P.value X :=
  sum_nonneg fun L _ => mul_nonneg (P.nn L) (price_nonneg _ _)

omit [Nonempty ι] [DecidableEq ι] in
theorem total : width P.w univ = ∑ L, P.w L := by
  apply sum_congr rfl
  intro L _
  split
  · rfl
  · rename_i no; exact (P.proper L no).symm

variable [Fintype I] (S : I → Finset ι)

theorem labels_value [DecidableEq I] (t : I → ℕ) :
    P.value (target S t) = ∑ i, t i * width P.w (S i) := by
  simp only [value,price_target,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [width,mul_sum]
  refine sum_congr rfl fun L _ => ?_
  by_cases yes : Cross L (S i) <;> simp [yes,mul_comm]

variable [Nonempty I]

theorem supply_value (x : I → ℕ) (k : ℕ) :
    P.value (supply S x k) =
      (∑ L, P.w L * bits (branches L S x)) + k * width P.w univ := by
  rw [P.total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  by_cases yes : Cross L univ
  · rw [price_supply L S yes,mul_add,mul_comm (k:ℝ)]
  · simp [P.proper L yes]

theorem selector (x : I → ℕ) (k : ℕ) :
    P.value (supply S x k) = P.value (supply S x 0) + k * width P.w univ := by
  simp only [P.supply_value,Nat.cast_zero,zero_mul,add_zero]

theorem comparison [DecidableEq I] {t x : I → ℕ} {k : ℕ}
    (h : target S t ≤ supply S x k) :
    ∑ i, t i * width P.w (S i) ≤
      (∑ L, P.w L * bits (branches L S x)) + k * width P.w univ := by
  rw [← P.labels_value,← P.supply_value]
  exact P.mono h

end Cuts

omit [Nonempty ι] in
def line (x : ι → ℝ) : Cuts ι := ⟨gap x,gap_nonneg x,gap_zero x⟩

omit [Nonempty ι] in
theorem line_width (x : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) :
    width (line x).w s = s.sup' hs x - s.inf' hs x :=
  sum_gap x s hs

#print axioms Cuts.comparison
#print axioms Cuts.selector
#print axioms line_width
end ATG.Geo
