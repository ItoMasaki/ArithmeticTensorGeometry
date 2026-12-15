import PartitionSupply

/-! Group the partition weights by the four singletons and a fixed
balanced cut, allowing any of the five groups to be empty. -/
namespace ATG.Partition
open Finset

theorem split_weight {D : Type} [Fintype D] (P : D → Finset (Fin 4))
    (L : Finset (Fin 4)) (two : L.card = 2) (ok : ∀ d, P d = L ∨ ∃ i, P d = {i})
    (c : Finset (Fin 4) → ℝ) :
    (Fintype.card {d // P d = L} : ℝ) * c L +
      ∑ i : Fin 4, (Fintype.card {d // P d = {i}} : ℝ) * c {i} = ∑ d, c (P d) := by
  have count (M : Finset (Fin 4)) :
      (Fintype.card {d // P d = M} : ℝ) * c M = ∑ d, if P d = M then c M else 0 := by
    rw [Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul]
  have ne (i : Fin 4) : L ≠ {i} := by
    intro eq
    simp [eq] at two
  simp only [count]
  rw [sum_comm (s := (univ : Finset (Fin 4))),← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rcases ok d with eq|⟨i,eq⟩
  · simp [eq,ne]
  · simp [eq,(ne i).symm]

#print axioms split_weight
end ATG.Partition
