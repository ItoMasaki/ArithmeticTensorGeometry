import GeoDualQuote
import GeoDualTrim

/-! For an arbitrary four-site measure, first delete the alternating
partition and then split the remaining diagonal gap. The removed mass
reduces the selector price as well as the widths of crossing branches. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

/-- Deletion subtracts the same mass from each side and leaves the
diagonals unchanged. -/
theorem diagonalGap_trim (P : Cuts (Fin 4)) :
    diagonalGap (trimAlternating P) = diagonalGap P + 2 * quadMass P {0,2} := by
  have sides (a b c : ℝ) : a - c + (b - c) = a + b - 2 * c := by ring
  simp +decide [diagonalGap,trim_width,Cross,sides,max_sub_sub_right]
  ring

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ} {z : ℝ}

/-- Charge the deleted mass once per demand bit crossing 02|13. -/
theorem four_general_split_quote (P : Cuts (Fin 4)) (hz : z ∈ Set.Icc 0 1)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤
      splitQuote (fun i => width (trimAlternating P).w (S i)) (width (trimAlternating P).w univ)
        (diagonalGap (trimAlternating P)) T t S x k z +
      quadMass P {0,2} * ∑ a, if Cross {0,2} (T a) then (t a : ℝ) else 0 := by
  rw [← sub_le_iff_le_add,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (four_split_quote _ (trim_tight P) hz rel)
  intro a _
  rw [trim_width]
  split <;> ring

/-- The alternating mass is half the perimeter minus the full width.
No intersection or nondegeneracy condition is needed. -/
theorem four_hilbert_general_split_quote
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Fin 4 → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (hz : z ∈ Set.Icc 0 1) (rel : target T t ≤ supply S x k) :
    let δ := hilbertWidth univ univ_nonempty p
    let b := (dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 3) + dist (p 3) (p 0)) / 2 - δ
    let g := dist (p 0) (p 2) + dist (p 1) (p 3) -
      max (dist (p 0) (p 1) + dist (p 2) (p 3)) (dist (p 0) (p 3) + dist (p 1) (p 2))
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      splitQuote (fun i => hilbertWidth (S i) (hs i) p - if Cross {0,2} (S i) then b else 0)
        (δ - b) (g + 2 * b) T t S x k z +
      b * ∑ a, if Cross {0,2} (T a) then (t a : ℝ) else 0 := by
  obtain ⟨Q,w,pairs⟩ := hilbert_cuts p
  have mass : (width Q.w {0,1} + width Q.w {1,2} + width Q.w {2,3} + width Q.w {3,0}) / 2 -
      width Q.w univ = quadMass Q {0,2} := by linarith only [cycle_perimeter Q]
  have full : Cross ({0,2} : Finset (Fin 4)) univ := by unfold Cross; decide
  have h := four_general_split_quote Q hz rel
  rw [diagonalGap_trim] at h
  simpa only [trim_width,full,if_true,diagonalGap,← w,← pairs,mass] using h

#print axioms diagonalGap_trim
#print axioms four_general_split_quote
#print axioms four_hilbert_general_split_quote
end ATG.Geo
