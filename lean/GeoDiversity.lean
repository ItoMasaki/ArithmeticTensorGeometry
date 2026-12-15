import GeoCut

/-! A nonnegative weighted sum of cut indicators is a diversity,
possibly vanishing on some pairs. Each cut separates either zero or
two of the three pairs of a triple. -/
noncomputable section
namespace ATG.Geo
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def width (w : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ L : Finset ι, if Cross L s then w L else 0

theorem width_nonneg (w : Finset ι → ℝ) (hw : ∀ L, 0 ≤ w L) (s : Finset ι) :
    0 ≤ width w s := by
  apply sum_nonneg
  intro L _
  split
  · exact hw _
  · exact le_rfl

theorem width_mono (w : Finset ι → ℝ) (hw : ∀ L, 0 ≤ w L) : Monotone (width w) := by
  intro s t h
  unfold width
  refine sum_le_sum fun L _ => ?_
  by_cases cs : Cross L s
  · rw [if_pos cs]
    obtain ⟨⟨i,hi,li⟩,j,hj,lj⟩ := cs
    have ct : Cross L t := ⟨⟨i,h hi,li⟩,j,h hj,lj⟩
    rw [if_pos ct]
  rw [if_neg cs]
  split
  · exact hw _
  · exact le_rfl

@[simp] theorem width_empty (w : Finset ι → ℝ) : width w ∅ = 0 := by
  simp [width,Cross]

@[simp] theorem width_singleton (w : Finset ι → ℝ) (i : ι) : width w {i} = 0 := by
  simp [width,Cross]

variable [DecidableEq ι]

theorem width_triple (w : Finset ι → ℝ) (i j k : ι) :
    2*width w {i,j,k} = width w {i,j} + width w {j,k} + width w {k,i} := by
  unfold width
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> by_cases hk : k ∈ L <;>
    simp [Cross,hi,hj,hk,two_mul]

theorem width_union_le (w : Finset ι → ℝ) (hw : ∀ L, 0 ≤ w L)
    {s t : Finset ι} (h : (s ∩ t).Nonempty) :
    width w (s ∪ t) ≤ width w s + width w t := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨is,it⟩ := mem_inter.mp hi
  unfold width
  rw [← sum_add_distrib]
  refine sum_le_sum fun L _ => ?_
  have pos : ∀ s, 0 ≤ if Cross L s then w L else 0 := by
    intro u
    split
    · exact hw L
    · exact le_rfl
  have cap : (if Cross L (s ∪ t) then w L else 0) ≤ w L := by
    split
    · exact le_rfl
    · exact hw L
  by_cases hs : Cross L s
  · rw [if_pos hs]
    exact cap.trans (le_add_of_nonneg_right (pos t))
  by_cases ht : Cross L t
  · rw [if_pos ht]
    exact cap.trans (le_add_of_nonneg_left (pos s))
  have whole : ¬ Cross L (s ∪ t) := by
    rintro ⟨⟨a,ha,la⟩,b,hb,lb⟩
    by_cases li : i ∈ L
    · rcases mem_union.mp hb with bs|bt
      · exact hs ⟨⟨i,is,li⟩,b,bs,lb⟩
      · exact ht ⟨⟨i,it,li⟩,b,bt,lb⟩
    · rcases mem_union.mp ha with as'|at'
      · exact hs ⟨⟨a,as',la⟩,i,is,li⟩
      · exact ht ⟨⟨a,at',la⟩,i,it,li⟩
  rw [if_neg whole,if_neg hs,if_neg ht,add_zero]

#print axioms width_triple
#print axioms width_union_le
end ATG.Geo
