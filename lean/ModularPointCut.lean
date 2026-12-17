import ModularRankMono
import ModularRankProduct
import ModularRankSum
import ModularCutValue
import ModularMetric
import ModularPair

/-! Nontrivial bipartitions give actual modular points on all based
tensors. Their metric spaces collapse the two halves to the endpoints
of a unit interval. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cutPoint (L : Finset ι) (h : Cross L univ) : ModularPoint ι where
  Φ X := cutRank L X
  mono _ _ hxy := Nat.cast_le.mpr (cutRank_mono L hxy)
  product X := by rw [cutRank_product,Nat.cast_prod]
  sum X := by
    obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := h
    rw [cutRank_sum L ⟨a,ha⟩ ⟨b,hb⟩,Nat.cast_sum]

theorem point_nonempty (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    Nonempty (ModularPoint ι) := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne ι
  exact ⟨cutPoint {a} ⟨⟨a,mem_univ _,mem_singleton_self _⟩,
    b,mem_univ _,fun e => ne (mem_singleton.mp e).symm⟩⟩

theorem pair_point_unique : ∃! P : ModularPoint Bool, ∀ X, P.Φ X = (boolMatrix X).rank :=
  ⟨(point_nonempty Bool).some,(point_nonempty Bool).some.pair_value,fun P _ => P.pair_unique _⟩

theorem cutPoint_price (L : Finset ι) (h : Cross L univ) (s : Finset ι) :
    (cutPoint L h).price s = if Cross L s then 1 else 0 := by
  rw [ModularPoint.price]
  change Real.log (cutRank L (diag s 1) : ℝ) / Real.log 2 = _
  rw [cutRank_diag]
  split
  · rw [Nat.cast_ofNat,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  · simp

theorem cutPoint_dist (L : Finset ι) (h : Cross L univ) (i j : ι) :
    dist ((cutPoint L h).place i) ((cutPoint L h).place j) =
      |(if i ∈ L then 1 else 0 : ℝ) - (if j ∈ L then 1 else 0 : ℝ)| := by
  rw [ModularPoint.place_dist,ModularPoint.wire,cutPoint_price]
  by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> simp [Cross,hi,hj]

/-- A seed of positive diameter, with both endpoints realized. -/
theorem unit_pair {i j : ι} (ne : i ≠ j) :
    ∃ P : ModularPoint ι, P.wire i j = 1 := by
  have h : Cross {i} univ := ⟨⟨i,by simp⟩,j,by simp [ne.symm]⟩
  refine ⟨cutPoint _ h,?_⟩
  rw [← ModularPoint.place_dist,cutPoint_dist]
  simp [ne.symm]

#print axioms cutPoint
#print axioms point_nonempty
#print axioms pair_point_unique
#print axioms cutPoint_price
#print axioms cutPoint_dist
#print axioms unit_pair
end ATG.Geo
