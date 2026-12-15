import PartitionFour
import PartitionRank
import PartitionFixed
import PartitionDiagonal
import PartitionGreedy
import PartitionWords

/-! Exact arithmetic bounds for four-site products. The minimum crossing
bit count controls a diagonal restriction from below and gives a fixed
cut decomposition from above. A supplied packing can improve the lower
bound all the way to equality. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
    {S : I → Finset (Fin 4)} {t : I → ℕ} {p : ℕ}

theorem Packing.lower (h : Packing S t p) :
    2 ^ p ≤ rank (target S t).entries := by
  obtain ⟨e,he⟩ := h.diagonal
  obtain ⟨J,_,L,hL,eq⟩ := (rank_least (target S t).entries).1
  rw [← eq]
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    diagonal_lower 3 e (by intro x; rw [he]; split_ifs <;> rfl) hL

/-- Copy a diagonal restriction letter by letter. -/
theorem Packing.power_diagonal (h : Packing S t p) (n : ℕ) :
    ∃ word : ∀ i, (Fin n → Fin p → Fin 2) → Axis (target S t).axis n i,
      ∀ x : Fin 4 → Fin n → Fin p → Fin 2,
        power (target S t).entries n (fun i => word i (x i)) =
          if ∀ i, x i = x 3 then 1 else 0 := by
  obtain ⟨e,he⟩ := h.diagonal
  let D := Fin n → Fin p → Fin 2
  let word : ∀ i, D → Axis (target S t).axis n i := fun i w k => e i (w k)
  have diag (x : Fin 4 → D) : power (target S t).entries n (fun i => word i (x i)) =
      if ∀ i, x i = x 3 then 1 else 0 := by
    unfold power word
    simp_rw [he]
    by_cases hx : ∀ i, x i = x 3
    · simp [hx]
    · rw [if_neg hx]
      obtain ⟨i,hi⟩ := not_forall.mp hx
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
      exact prod_eq_zero (mem_univ k) (if_neg fun hall => hk (hall i))
  exact ⟨word,diag⟩

theorem Packing.power_lower (h : Packing S t p) (n : ℕ) :
    (2 ^ p) ^ n ≤ rank (power (target S t).entries n) := by
  obtain ⟨word,diag⟩ := h.power_diagonal n
  obtain ⟨J,_,L,hL,eq⟩ := (rank_least (power (target S t).entries n)).1
  rw [← eq]
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    diagonal_lower 3 word (by intro x; rw [diag]; split_ifs <;> rfl) hL

theorem cut_upper {L : Finset (Fin 4)} (hc : Cross L univ) (n : ℕ) :
    rank (power (target S t).entries n) ≤ (2 ^ cutBits S t L) ^ n :=
  rank_le (fixed_subset L _ (target_fixed hc S t n).1)

theorem Packing.sharp (h : Packing S t p) {L : Finset (Fin 4)}
    (hc : Cross L univ) (eq : cutBits S t L = p) (n : ℕ) :
    rank (power (target S t).entries n) = (2 ^ p) ^ n := by
  exact le_antisymm (by rw [← eq]; exact cut_upper hc n) (h.power_lower n)

omit [DecidableEq I] in
/-- Pack any requested number of bits up to the greedy guarantee. -/
theorem packing_power_min (S : I → Finset (Fin 4)) (t : I → ℕ) (n : ℕ)
    (fit : p ≤ (minBits S t * n + 2) / 3) : Packing S (fun j => t j * n) p := by
  cases p with
  | zero => exact ⟨fun _ _ => none,fun b => Fin.elim0 b⟩
  | succ k =>
    apply packing_of_min_cut
    intro L hL
    change 3 * k < cutBits S (fun j => t j * n) L
    rw [cutBits_mul]
    exact lt_of_lt_of_le (by omega : 3 * k < minBits S t * n)
      (Nat.mul_le_mul_right n (minBits_le S t hL))

/-- Applies to every support family. Packing after regrouping the copies
keeps the rounding loss below one bit in total. -/
theorem target_bounds (S : I → Finset (Fin 4)) (t : I → ℕ) (n : ℕ) :
    2 ^ ((minBits S t * n + 2) / 3) ≤ rank (power (target S t).entries n) ∧
    rank (power (target S t).entries n) ≤ 2 ^ (minBits S t * n) := by
  constructor
  · unfold rank
    rw [target_words]
    exact (packing_power_min S t n le_rfl).lower
  · obtain ⟨L,hL,eq⟩ := minBits_attained S t
    rw [eq,pow_mul]
    exact cut_upper ((classify L).mpr (.inl hL)) n

#print axioms Packing.lower
#print axioms Packing.power_diagonal
#print axioms Packing.power_lower
#print axioms Packing.sharp
#print axioms packing_power_min
#print axioms target_bounds
end ATG.Partition
