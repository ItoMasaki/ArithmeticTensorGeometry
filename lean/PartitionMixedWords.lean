import PartitionMixedTarget
import PartitionSupply

/-! Apply the partition lower bound to the actual output of the
dyadic local maps. The supply cut may depend on the whole branch word.
The approximation is required only after the sum over all words. -/
namespace ATG.Partition
open ATG.Geo ATG.ModOrder ATG.Precision Finset
open scoped Classical

theorem mixed_word_lower {I T J : Type} [Fintype I] [Fintype T] [DecidableEq T] [Fintype J]
    (S : I → Finset (Fin 4)) (x : I → ℕ) (k n : ℕ)
    (W : T → Finset (Fin 4)) (t : T → ℕ) (m : ℕ)
    (L : (Fin n → I) → Finset (Fin 4)) (hc : ∀ w, L w ∈ cuts)
    (f : Maps (Axis (target W t).axis m) (Axis (supply S x k).axis n) J)
    {K b p q : ℕ} (bound : Bounded K f)
    (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^b)
    (acc : Accuracy q (power (target W t).entries m)
      (run f (power (supply S x k).entries n)))
    (pack : Packing W (fun j => t j * m) p) (tiny : 4*p < q) :
    2^p ≤ (Fintype.card J * ∑ w : Fin n → I, ∏ j,
      (2^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0))) *
      (2*(4*K+b) + 3*p + 1) := by
  obtain ⟨D,_,P,dec,card⟩ := supply_bounded S x k n L hc f bound size
  rw [← card]
  exact (mixed_repacked W t m (4*K+b) pack tiny).trans
    (Nat.mul_le_mul_right _ (mixedRank_le dec acc))

#print axioms mixed_word_lower
end ATG.Partition
