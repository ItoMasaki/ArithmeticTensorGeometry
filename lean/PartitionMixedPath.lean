import PartitionMixedTarget
import PartitionPath
import PartitionRate

/-! When a packing meets a cut, mixed partition rank has the same
exponential rate as exact partition rank at linear height and
sufficient precision. State the rate without rounding real logarithms. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Precision Filter Finset

theorem Packing.mixed_rate_sharp {I : Type} [Fintype I] [DecidableEq I]
    {S : I → Finset (Fin 4)} {t : I → ℕ} {p : ℕ} (pack : Packing S t p)
    {L : Finset (Fin 4)} (hc : L ∈ cuts) (eq : cutBits S t L = p)
    (K s : ℕ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 4*(p*n) < q →
      2^((s*p - 1)*n) ≤ (mixedRank (power (target S t).entries n) (K*n) q)^s ∧
      mixedRank (power (target S t).entries n) (K*n) q ≤ 2^(p*n) := by
  filter_upwards [mixed_rate K p s hs] with n rate
  intro q tiny
  refine ⟨rate _ (pack.mixed_power (K*n) tiny),?_⟩
  obtain ⟨J,_,Y,dec,acc,card⟩ := target_attain S t hc n (K*n) q
  rw [eq] at card
  exact (mixedRank_le dec acc).trans_eq card

namespace Path

theorem mixed_bounds (n h q : ℕ) (tiny : 4*n < q) :
    2^n ≤ mixedRank (power (target edges bits).entries n) h q * (2*h + 3*n + 1) ∧
    mixedRank (power (target edges bits).entries n) h q ≤ 2^n := by
  constructor
  · simpa only [one_mul] using packed.mixed_power (n := n) h (q := q) (by simpa using tiny)
  · obtain ⟨J,_,Y,dec,acc,card⟩ := target_attain edges bits
      (show ({0,1} : Finset (Fin 4)) ∈ cuts by decide) n h q
    rw [show cutBits edges bits {0,1} = 1 from middle_bits,one_mul] at card
    exact (mixedRank_le dec acc).trans_eq card

theorem mixed_tenth :
    34 ≤ mixedRank (power (target edges bits).entries 10) 0 41 := by
  have lower := (mixed_bounds 10 0 41 (by decide)).1
  omega

theorem mixed_growth (K s : ℕ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 4*n < q →
      2^((s-1)*n) ≤ (mixedRank (power (target edges bits).entries n) (K*n) q)^s ∧
      mixedRank (power (target edges bits).entries n) (K*n) q ≤ 2^n := by
  simpa only [one_mul,mul_one] using packed.mixed_rate_sharp
    (show ({0,1} : Finset (Fin 4)) ∈ cuts by decide) middle_bits K s hs

#print axioms Packing.mixed_rate_sharp
#print axioms mixed_bounds
#print axioms mixed_tenth
#print axioms mixed_growth
end Path
end ATG.Partition
