import GeoGramCut
import GeoGramWidths

/-! Pair realizability fixes all proper widths. For the complete cut
profile the one additional test is equality of the full width with
that of a Gram realization. This test is independent of the factor. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision ATG.ModOrder Finset

variable (P : Cuts (Fin 4))

def gramPlacement (h : 0 ≤ (distanceGram (cutDistance P)).det) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Classical.choose ((cut_realizable_iff P).mpr h)

theorem gramPlacement_pairs (h : 0 ≤ (distanceGram (cutDistance P)).det) :
    ∀ i j, cutDistance P i j = dist (gramPlacement P h i) (gramPlacement P h j) :=
  Classical.choose_spec ((cut_realizable_iff P).mpr h)

def GramFull : Prop :=
  ∃ h : 0 ≤ (distanceGram (cutDistance P)).det,
    width P.w univ = hilbertWidth univ univ_nonempty (gramPlacement P h)

theorem gram_full_of_hilbert {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E) (w : ∀ s hs, width P.w s = hilbertWidth s hs p) : GramFull P := by
  obtain ⟨pairs,total⟩ := (cut_hilbert_widths_iff P p).mp w
  have h := (cut_gram_iff P).mp (distanceGram_psd p pairs)
  exact ⟨h,total.trans (hilbert_congr _ _ p _ (fun i j =>
    (pairs i j).symm.trans (gramPlacement_pairs P h i j)))⟩

theorem gram_full_iff : GramFull P ↔ ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
    ∀ s hs, width P.w s = hilbertWidth s hs p := by
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨gramPlacement P h,(cut_hilbert_widths_iff P _).mpr ⟨gramPlacement_pairs P h,eq⟩⟩
  rintro ⟨p,w⟩
  exact gram_full_of_hilbert P p w

/-- Restricting to the full Gram condition is exact for the geometric
target question. This equivalence imposes no regional relaxation. -/
theorem gram_target_iff {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (S : I → Finset (Fin 4)) (hs : ∀ i, (S i).Nonempty) :
    (∀ Q : Cuts (Fin 4), GramFull Q → Q.TargetTest S) ↔
    ∀ (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) t x k, target S t ≤ supply S x k →
      ∑ i, (t i : ℝ) * hilbertWidth (S i) (hs i) p ≤
        sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
          (k : ℝ) * hilbertWidth univ univ_nonempty p := by
  constructor
  · intro test p t x k rel
    obtain ⟨Q,w,_⟩ := hilbert_cuts p
    simp only [← w]
    exact test Q (gram_full_of_hilbert Q p w) t x k rel
  intro test Q full t x k rel
  obtain ⟨p,w⟩ := (gram_full_iff Q).mp full
  simpa only [← w] using test p t x k rel

#print axioms gramPlacement_pairs
#print axioms gram_full_of_hilbert
#print axioms gram_full_iff
#print axioms gram_target_iff
end ATG.Geo
