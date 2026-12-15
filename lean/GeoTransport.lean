import GeoEnvelope
import GeoSpan

/-! Motion of the envelope is bounded by the total travel of its sites
weighted by singleton cut prices. Labels visible at just one site have
zero width and incur no cost, even if that site moves. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hilbert_cross_transport (s : Finset ι) (hs : s.Nonempty) (p q : ι → E) :
    hilbertWidth s hs p - hilbertWidth s hs q ≤
      ∑ i, if Cross {i} s then dist (p i) (q i) else 0 := by
  by_cases many : 1 < s.card
  · have sep (i : ι) : Cross {i} s ↔ i ∈ s := by
      constructor
      · rintro ⟨⟨j,hj,h⟩,_⟩
        rwa [mem_singleton.mp h] at hj
      · intro hi
        obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
        exact ⟨⟨i,hi,mem_singleton_self i⟩,j,hj,by simpa using ne⟩
    simp only [sep,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact (le_abs_self _).trans ((hilbert_geometry s hs).2.2.2 p q)
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by have := card_pos.mpr hs; omega)
    obtain ⟨P,hP,_⟩ := hilbert_cuts p
    obtain ⟨Q,hQ,_⟩ := hilbert_cuts q
    simp [← hP,← hQ,Cross]

variable [Nonempty ι] [Fintype I] [DecidableEq I]

theorem claim_transport {X : Based ι} (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (t : I → ℕ) (h : target S t ≤ X) (p q : ι → E) :
    (∑ j, (t j : ℝ) * hilbertWidth (S j) (hs j) p) -
      (∑ j, (t j : ℝ) * hilbertWidth (S j) (hs j) q) ≤
        ∑ i, price {i} X * dist (p i) (q i) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j, ∑ i, (if Cross {i} (S j) then (t j : ℝ) else 0) * dist (p i) (q i) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub]
      refine (mul_le_mul_of_nonneg_left (hilbert_cross_transport _ (hs j) p q)
        (Nat.cast_nonneg (t j))).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul,← price_target]
      exact mul_le_mul_of_nonneg_right (price_mono _ h) dist_nonneg

theorem envelope_transport (X : Based ι) (p q : ι → E) :
    |envelope X p - envelope X q| ≤ ∑ i, price {i} X * dist (p i) (q i) := by
  have bound (u v : ι → E) :
      envelope X u - envelope X v ≤ ∑ i, price {i} X * dist (u i) (v i) := by
    refine sub_le_iff_le_add.mpr (csSup_le (claims_nonempty X u) ?_)
    rintro r (rfl | ⟨J,fin,dec,S,hs,t,h,rfl⟩)
    · exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (price_nonneg _ _) dist_nonneg)
        (envelope_nonneg X v)
    · exact (sub_le_iff_le_add.mp (claim_transport S hs t h u v)).trans
        (add_le_add_left (claim_le v S hs t h) _)
  rw [abs_sub_le_iff]
  exact ⟨bound p q,by simpa only [dist_comm] using bound q p⟩

#print axioms claim_transport
#print axioms envelope_transport
end ATG.Geo
