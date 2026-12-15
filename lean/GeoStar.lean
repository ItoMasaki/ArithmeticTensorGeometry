import GeoLineEnds

/-! Folding a cut and its complement towards a common site preserves
the widths of all supports, including those outside the star. -/
namespace ATG.Geo
open Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι]

theorem cross_compl (L s : Finset ι) : Cross Lᶜ s ↔ Cross L s := by
  simp only [Cross,mem_compl,not_not]
  exact and_comm

/-- Choose the side containing the center for each positive-weight cut.
No condition on the lengths of the incident wires is needed. -/
theorem star_oriented (P : Cuts ι) (c : ι) (b : I → ι) :
    ∃ Q : Cuts ι, (∀ s, width Q.w s = width P.w s) ∧
      Oriented Q (fun i => {c,b i}) (fun _ => c) b := by
  let Q : Cuts ι := {
    w := fun L => if c ∈ L then P.w L + P.w Lᶜ else 0
    nn := by
      intro L
      split
      · exact add_nonneg (P.nn _) (P.nn _)
      · exact le_rfl
    proper := by
      intro L h
      have h' : ¬ Cross Lᶜ univ := mt (cross_compl L univ).mp h
      simp [P.proper L h,P.proper Lᶜ h'] }
  refine ⟨Q,?_,?_⟩
  · intro s
    let f := fun L => if c ∉ L ∧ Cross L s then P.w L else 0
    let g := fun L => if c ∈ L ∧ Cross L s then P.w L else 0
    let e : Finset ι ≃ Finset ι := ⟨fun L => Lᶜ,fun L => Lᶜ,compl_compl,compl_compl⟩
    calc
      width Q.w s = ∑ L, (g L + f Lᶜ) := by
        refine sum_congr rfl fun L _ => ?_
        by_cases h : c ∈ L <;> by_cases h' : Cross L s <;>
          simp [Q,f,g,cross_compl,h,h']
      _ = ∑ L, (g L + f L) := by
        rw [sum_add_distrib,sum_add_distrib]
        exact congrArg ((∑ L, g L) + ·) (Equiv.sum_comp e f)
      _ = width P.w s := by
        refine sum_congr rfl fun L _ => ?_
        by_cases h : c ∈ L <;> simp [f,g,h]
  · intro L hL i
    have hc : c ∈ L := by
      by_contra h
      simp [Q,h] at hL
    intro h
    refine ⟨hc,?_⟩
    obtain ⟨j,hj,hjL⟩ := h.2
    rcases mem_insert.mp hj with rfl|hj
    · exact (hjL hc).elim
    · exact (mem_singleton.mp hj) ▸ hjL

#print axioms cross_compl
#print axioms star_oriented
end ATG.Geo
