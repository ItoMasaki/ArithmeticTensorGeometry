import GeoQuadQuote
import GeoQuadDistance
import GeoHilbert

/-! The Euclidean four-point constraint bounds the cost of all
crossing cuts, for arbitrary finite demand and supply menus. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real

variable {I A E : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : I → Finset (Fin 4)} {T : A → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

/-- Only the six pair widths have to agree with Hilbert distances.
The scale may come from any nonnegative cut representation. -/
theorem four_euclidean_quote (P : Cuts (Fin 4)) (p : Fin 4 → E)
    (pairs : ∀ i j, width P.w {i,j} = dist (p i) (p j))
    (rel : target T t ≤ supply S x k) :
    ∑ i, (t i : ℝ) * width P.w (T i) ≤ √2 * P.quoteSupply S x k := by
  obtain ⟨e,s0,s1,s2,s3,a,b,c,h0,h1,h2,h3,hc,hb,ha,H⟩ := sorted_profile P
  have first := four_profile_quote H h0 h1 h2 h3 hc hb ha rel
  have cross := quad_sums_le (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3))
  simp only [← pairs] at cross
  rw [max_eq_right (by linarith only [H.d01,H.d23,H.d02,H.d13,ha] :
    width P.w {e 0,e 1} + width P.w {e 2,e 3} ≤
    width P.w {e 0,e 2} + width P.w {e 1,e 3})] at cross
  have factor := quadFactor_le_sqrt_two hc hb
    (show 4*b ≤ width P.w {e 0,e 3} + width P.w {e 1,e 2} by
      linarith only [H.d03,H.d12,h0,h1,h2,h3,ha])
    (by rw [show width P.w {e 0,e 3} + width P.w {e 1,e 2} - 2*(b-c) =
          width P.w {e 0,e 2} + width P.w {e 1,e 3} by
            linarith only [H.d02,H.d13,H.d03,H.d12]]
        exact cross)
  have nn : 0 ≤ P.quoteSupply S x k := by
    have pos := lt_of_lt_of_le zero_lt_one (quadFactor_one hc hb
      (width P.w {e 0,e 3} + width P.w {e 1,e 2}))
    exact nonneg_of_mul_nonneg_right
      ((sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (width_nonneg _ P.nn _)).trans first) pos
  exact first.trans (mul_le_mul_of_nonneg_right factor nn)

/-- Uniform bound, including all coincident and collinear placements. -/
theorem four_hilbert_quote_sqrt_two (p : Fin 4 → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤ √2 *
      (sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p) := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts p
  simp only [← w]
  exact four_euclidean_quote P p pairs rel

#print axioms four_euclidean_quote
#print axioms four_hilbert_quote_sqrt_two
end ATG.Geo
