import GeoThreeSupply
import GeoHilbert

/-! Consequences for placed tensors. For each fixed family of subsets
there is a Flat at the prescribed scale. Coincident placements require
no division by the total width. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I A E : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem three_hilbert_supply {T : A → Finset ι} {S : I → Finset ι}
    (small : Fintype.card ι ≤ 3) (p : ι → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    {t : A → ℕ} {x : I → ℕ} {j k : ℕ} (rel : supply T t j ≤ supply S x k) :
    sumPrice (fun a => hilbertWidth (T a) (ht a) p) t (hilbertWidth univ univ_nonempty p) +
        (j : ℝ) * hilbertWidth univ univ_nonempty p ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w]
  exact three_supply_quote P small rel

variable [DecidableEq I]

theorem three_flat_exists (P : Cuts ι) (S : I → Finset ι) (small : Fintype.card ι ≤ 3) :
    ∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ), F.scale = width P.w univ := by
  rcases (width_nonneg _ P.nn univ).eq_or_lt with zero|pos
  · have vanish := Cuts.width_of_zero_total zero.symm
    exact ⟨⟨fun _ => 0,fun _ _ _ => le_rfl,0,le_rfl,fun _ => by simp [vanish],
      fun _ _ => by simp [sumPrice,vanish]⟩,zero⟩
  · exact (three_flat_iff_supply P S small pos).mpr (three_supply P S small)

theorem three_hilbert_flat_exists (small : Fintype.card ι ≤ 3) (p : ι → E)
    (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty) :
    ∃ F : Flat S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p),
      F.scale = hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  have widths : (fun i => hilbertWidth (S i) (hs i) p) = (fun i => width P.w (S i)) :=
    funext fun i => (w _ (hs i)).symm
  rw [widths,← w univ univ_nonempty]
  exact three_flat_exists P S small

#print axioms three_hilbert_supply
#print axioms three_flat_exists
#print axioms three_hilbert_flat_exists
end ATG.Geo
