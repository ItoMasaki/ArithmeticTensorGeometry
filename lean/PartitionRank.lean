import PartitionBase
import SliceCount

/-! Partition rank as the least feasible count. On at least two sites,
each slice is a valid partition term, with one site on its first side. -/
namespace ATG.Partition
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} {K : Type} [Field K]

noncomputable def rank (X : Key A → K) : ℕ := sInf (counts X)

theorem rank_le {X : Key A → K} {r : ℕ} (h : r ∈ counts X) : rank X ≤ r :=
  Nat.sInf_le h

variable [Nontrivial ι]

theorem slice_subset (X : Key A → K) : ATG.Slices.counts X ⊆ counts X := by
  rintro r ⟨J,inst,⟨f,g,hg,eq⟩,card⟩
  refine ⟨Sigma J,inferInstance,fun j => {j.1},?_,(Fintype.card_sigma).trans card⟩
  refine ⟨?_,fun j x => f j.1 j.2 (x j.1),fun j => g j.1 j.2,?_,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := exists_ne j.1
    exact ⟨⟨j.1,mem_univ _,mem_singleton_self _⟩,⟨i,mem_univ _,by simpa using hi⟩⟩
  · intro j x y h
    exact congrArg (f j.1 j.2) (h j.1 (mem_singleton_self _))
  · intro j x y h
    have upd : Function.update x j.1 (y j.1) = y := by
      funext i
      by_cases hi : i = j.1
      · subst i
        simp
      · rw [Function.update_of_ne hi]
        exact h i (by simpa using hi)
    exact (hg j.1 j.2 x (y j.1)).symm.trans (congrArg (g j.1 j.2) upd)
  · intro x
    rw [Fintype.sum_sigma]
    exact eq x

theorem rank_le_slice {X : Key A → K} {r : ℕ} (h : r ∈ ATG.Slices.counts X) :
    rank X ≤ r :=
  rank_le (slice_subset X h)

theorem rank_least [∀ i, Fintype (A i)] (X : Key A → K) :
    IsLeast (counts X) (rank X) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h : Fintype.card (A i) ∈ ATG.Slices.counts X := ATG.Slices.one_axis X i
  exact ⟨Nat.sInf_mem ⟨_,slice_subset X h⟩,fun _ hr => rank_le hr⟩

#print axioms rank_le
#print axioms slice_subset
#print axioms rank_le_slice
#print axioms rank_least
end ATG.Partition
