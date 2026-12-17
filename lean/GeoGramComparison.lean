import GeoGramTarget
import GeoGramSeparation
import GeoRmsClifford

/-! Applying the finite distribution criterion to actual modular
comparisons. Neither of the earlier relaxations can certify these
thresholds on the corresponding examples. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Partition Finset Real

theorem gram_pair_finite_gain :
    ∃ b : ℝ, 1 + log 12 / log 2 < b ∧
      GramCover (cutPayoff cuts Clifford.S (fun _ => 1) Clifford.S (fun _ => 8) 1) b := by
  obtain ⟨b,strict,bound⟩ := gram_pair_strict_bound
  refine ⟨(1 + log 12 / log 2 + b)/2,by linarith only [strict],?_⟩
  apply gram_cover_of_strict _ _ _ _ _ (by decide) (by decide)
  intro P full one
  have h := bound P full
  rw [one,one_mul] at h
  simp only [Nat.cast_one]
  linarith only [h,strict]

namespace Clifford

theorem finite_separation {J : Type} {σ : J → RegionChord} (cover : CoversRatios σ) :
    target S t ≤ supply S x 1 ∧
      (¬ RegionCover σ (cutPayoff cuts S t S x 1) 5) ∧
      GramCover (cutPayoff cuts S t S x 1) (792/100) := by
  obtain ⟨rel,bad,bound⟩ := gram_region_separation cover
  refine ⟨rel,bad,gram_cover_of_strict S t S x 1 square_nonempty square_nonempty _ ?_⟩
  intro P full one
  have h := bound P full
  rw [one,one_mul] at h
  exact sharp_margin_lower.trans_le h

#print axioms finite_separation
end Clifford
#print axioms gram_pair_finite_gain
end ATG.Geo
