import GeoWordCost
import MixedWords

/-! For a singleton cut, the bits in the pinned axis and the bits
missing from the cut partition the entire dyadic demand. -/
namespace ATG.Geo
open ATG.Slices Finset
open scoped Classical

variable {ι A : Type} [Fintype A]

theorem site_mul_missing (T : A → Finset ι) (t : A → ℕ) (i : ι) :
    siteDim T (fun a => 2^t a) i * 2^(Cuts.missing {i} T t) = 2^(∑ a, t a) := by
  rw [siteDim,Cuts.missing,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  by_cases h : Cross {i} (T a) <;> simp [h]

theorem site_pow_le (T : A → Finset ι) (t : A → ℕ) (m : ℕ) (i : ι) :
    siteDim T (fun a => 2^t a) i ^ m ≤ 2^((∑ a, t a)*m) := by
  rw [pow_mul,← site_mul_missing T t i]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) _

/-- A common precision budget works for all choices of sites for the words. -/
theorem site_precision [Fintype ι] (T : A → Finset ι) (t : A → ℕ) {m q : ℕ}
    (h : Fintype.card ι*((∑ a, t a)*m) < q) :
    (∏ i, siteDim T (fun a => 2^t a) i ^ m) < 2^q := by
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  rw [mul_comm (Fintype.card ι),pow_mul]
  simpa only [prod_const,card_univ] using
    prod_le_prod' (s := univ) (fun i _ => site_pow_le T t m i)

#print axioms site_mul_missing
#print axioms site_pow_le
#print axioms site_precision
end ATG.Geo
