import PartitionTarget
import SliceExact

/-! On the path with edge dimensions 4, 2, 4, the middle edge is a
bottleneck that no singleton cut can isolate. -/
namespace ATG.Partition.Path
open ATG.ModOrder ATG.Precision ATG.Geo ATG.Slices Finset
open scoped Classical

def edges (i : Fin 3) : Finset (Fin 4) :=
  if i = 0 then {0,1} else if i = 1 then {1,2} else {2,3}

def bits (i : Fin 3) : ℕ := if i = 1 then 1 else 2

theorem packed : Packing edges bits 1 := by
  apply packing_of_connected
  unfold Cross
  decide

theorem middle : Cross ({0,1} : Finset (Fin 4)) univ := by
  unfold Cross
  decide

theorem middle_bits : (∑ j, if Cross {0,1} (edges j) then bits j else 0) = 1 := by
  have crosses (j : Fin 3) : Cross {0,1} (edges j) ↔ j = 1 := by
    unfold Cross
    revert j
    decide
  simp [crosses,bits]

private theorem dimensions (i : Fin 4) :
    siteDim edges (fun j => 2 ^ bits j) i = if i = 0 ∨ i = 3 then 4 else 8 := by
  have crosses (j : Fin 3) : Cross {i} (edges j) ↔ i ∈ edges j := by
    unfold Cross
    revert i j
    decide
  unfold siteDim
  simp_rw [crosses]
  fin_cases i <;> decide

theorem slice_rank (n : ℕ) :
    IsLeast (ATG.Slices.counts (power (target edges bits).entries n)) (4 ^ n) := by
  have eq : (univ.inf' univ_nonempty fun i => capacity {i} (target edges bits) ^ n) =
      4 ^ n := by
    simp_rw [← siteDim_target, dimensions]
    apply le_antisymm
    · exact (inf'_le _ (mem_univ (0 : Fin 4))).trans_eq (by simp)
    · apply le_inf'
      intro i _
      exact Nat.pow_le_pow_left (by split <;> decide) _
  exact eq ▸ target_rank edges n bits

theorem partition_rank (n : ℕ) :
    rank (power (target edges bits).entries n) = 2 ^ n := by
  simpa only [pow_one] using packed.sharp middle middle_bits n

theorem strict_gap {n : ℕ} (hn : 0 < n) {r : ℕ}
    (hr : r ∈ ATG.Slices.counts (power (target edges bits).entries n)) :
    rank (power (target edges bits).entries n) < r := by
  rw [partition_rank]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (by decide) hn.ne') ((slice_rank n).2 hr)

#print axioms partition_rank
#print axioms strict_gap
#print axioms packed
#print axioms middle
#print axioms middle_bits
#print axioms slice_rank
end ATG.Partition.Path
