import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Kill a family of linear forms while keeping a large set of coordinates
equal to one. Correcting the all-ones vector only on pivot columns works
over finite fields as well. -/
namespace ATG.Partition
open Finset
open scoped Classical

theorem free_rows {K D J : Type} [Field K] [Fintype D] [Fintype J]
    (F : J → D → K) :
    ∃ (s : Finset D) (v : D → K), Fintype.card D ≤ Fintype.card J + s.card ∧
      (∀ a ∈ s, v a = 1) ∧ (∀ j, ∑ a, v a * F j a = 0) := by
  let col : D → J → K := fun a j => F j a
  obtain ⟨P,p,hp,sp,li⟩ := exists_linearIndependent' K col
  letI := Fintype.ofInjective p hp
  have h : ∑ a, col a ∈ Submodule.span K (Set.range (col ∘ p)) := by
    rw [sp]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨(univ.image p)ᶜ, fun a => 1 - ∑ k, if p k = a then c k else 0, ?_, ?_, ?_⟩
  · have bound : (univ.image p).card ≤ Fintype.card J := by
      rw [card_image_of_injective _ hp, card_univ]
      simpa only [Module.finrank_pi] using li.fintype_card_le_finrank
    exact (card_add_card_compl (univ.image p)).symm.le.trans (Nat.add_le_add_right bound _)
  · intro a ha
    have ne : ∀ k, p k ≠ a := fun k eq => (mem_compl.mp ha) (mem_image.mpr ⟨k,mem_univ _,eq⟩)
    simp [ne]
  · intro j
    simp only [sub_mul, one_mul, sum_sub_distrib, sum_mul, ite_mul, zero_mul]
    rw [sub_eq_zero, sum_comm]
    simpa [sum_apply, col] using (congrFun hc j).symm

#print axioms free_rows
end ATG.Partition
