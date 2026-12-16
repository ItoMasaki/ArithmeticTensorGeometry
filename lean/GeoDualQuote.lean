import GeoDualTree
import GeoQuadBoundary

/-! Split the diagonal gap and charge the same fraction to each
affected support on both sides of a modular comparison. The selector
price stays fixed because the replacement preserves the total width. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

def splitLoad (T : A → Finset (Fin 4)) (t : A → ℕ) (z : ℝ) : ℝ :=
  z * diagonalLoad {0,2} T t + (1-z) * diagonalLoad {1,3} T t

theorem splitLoad_eq (T : A → Finset (Fin 4)) (t : A → ℕ) (z : ℝ) :
    splitLoad T t z = ∑ a, (t a : ℝ) * splitCharge z (T a) := by
  rw [splitLoad, diagonalLoad, diagonalLoad, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by unfold splitCharge; ring

theorem splitCharge_nonneg {z : ℝ} (hz : z ∈ Set.Icc 0 1) (s : Finset (Fin 4)) :
    0 ≤ splitCharge z s := by
  have h := hz.1
  have k := sub_nonneg.mpr hz.2
  unfold splitCharge
  positivity

/-- W contains the original branch widths. Each branch receives its
own discount before the log-sum is evaluated. -/
def splitQuote (W : I → ℝ) (δ g : ℝ) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ) (z : ℝ) : ℝ :=
  sumPrice (fun i => W i - g * splitCharge z (S i)) x δ +
    (k : ℝ) * δ + g * splitLoad T t z

variable {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ} {z : ℝ}
    (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
include tight

/-- Simultaneous bounds on every split. The upper estimate accounts
for the reduction of the supply price before adding back demand loss. -/
theorem four_split_quote [DecidableEq A] (hz : z ∈ Set.Icc 0 1)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤
      splitQuote (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) T t S x k z := by
  obtain ⟨Q,one,total,charge⟩ := split_diagonal_tree P tight z hz
  have exactPrice := four_quote Q one rel
  have reduce (s) : width P.w s - diagonalGap P * splitCharge z s = width Q.w s :=
    by rw [← charge,sub_sub_cancel]
  rw [splitQuote, ← sub_le_iff_le_add, splitLoad_eq, mul_sum, ← sum_sub_distrib]
  simp only [reduce, ← total]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) exactPrice
  intro a _
  rw [mul_left_comm (diagonalGap P), ← mul_sub, reduce]

theorem splitQuote_le (hz : z ∈ Set.Icc 0 1) :
    splitQuote (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) T t S x k z ≤
      P.quoteSupply S x k + diagonalGap P * splitLoad T t z := by
  obtain ⟨Q,_,total,charge⟩ := split_diagonal_tree P tight z hz
  have reduce (s) : width P.w s - diagonalGap P * splitCharge z s = width Q.w s :=
    by rw [← charge,sub_sub_cancel]
  have dom (s) : width Q.w s ≤ width P.w s := by
    rw [← reduce]
    exact sub_le_self _ (mul_nonneg (diagonalGap_nonneg P tight) (splitCharge_nonneg hz s))
  unfold splitQuote
  apply add_le_add_right
  simp only [reduce, ← total]
  exact four_quote_dominates P _ dom (width_nonneg Q.w Q.nn univ)
    (fun h => Cuts.width_of_zero_total (P := Q) h)

/-- The supply-aware price is at least as strong as the previous
additive estimate for one of the two endpoints. -/
theorem splitQuote_endpoint :
    ∃ z ∈ Set.Icc (0:ℝ) 1,
      splitQuote (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) T t S x k z ≤
        P.quoteSupply S x k +
          diagonalGap P * min (diagonalLoad {0,2} T t) (diagonalLoad {1,3} T t) := by
  rcases le_total (diagonalLoad {0,2} T t) (diagonalLoad {1,3} T t) with left|right
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    simpa [splitLoad,min_eq_left left] using
      splitQuote_le (S := S) (T := T) (x := x) (t := t) (k := k) P tight
        (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
  simpa [splitLoad,min_eq_right right] using
    splitQuote_le (S := S) (T := T) (x := x) (t := t) (k := k) P tight
      (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)

omit tight in
theorem four_hilbert_split_quote [DecidableEq A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Fin 4 → E)
    (crossing : ∃ t u : ℝ, t ∈ Set.Icc 0 1 ∧ u ∈ Set.Icc 0 1 ∧
      (1-t) • p 0 + t • p 2 = (1-u) • p 1 + u • p 3)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (hz : z ∈ Set.Icc 0 1) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      splitQuote (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p)
        (dist (p 0) (p 2) + dist (p 1) (p 3) -
          max (dist (p 0) (p 1) + dist (p 2) (p 3)) (dist (p 0) (p 3) + dist (p 1) (p 2)))
        T t S x k z := by
  obtain ⟨Q,w,pairs⟩ := hilbert_cuts p
  have eq := hilbert_cycle p crossing
  simp only [← w,← pairs] at eq ⊢
  exact four_split_quote Q eq hz rel

#print axioms splitLoad_eq
#print axioms splitCharge_nonneg
#print axioms four_split_quote
#print axioms splitQuote_le
#print axioms splitQuote_endpoint
#print axioms four_hilbert_split_quote
end ATG.Geo
