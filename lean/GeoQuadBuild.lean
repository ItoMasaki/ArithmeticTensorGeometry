import GeoQuadData
import GeoFourChoice

/-! Realize four nonnegative pendant lengths and a single internal
edge as cuts in the original site labels. The two sides of the
internal edge are interchangeable for the one-balanced test. -/
namespace ATG.Geo
open Finset
open scoped Classical

theorem build_profile (e : Equiv.Perm (Fin 4)) {s0 s1 s2 s3 a : ℝ}
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) (ha : 0 ≤ a) :
    ∃ Q : Cuts (Fin 4), Q.OneBalanced ∧ Profile Q e s0 s1 s2 s3 a 0 0 := by
  let L : Finset (Fin 4) := {e 0,e 1}
  have pair : L.card = 2 := by simp +decide [L]
  have proper : Cross L univ :=
    ⟨⟨e 0,mem_univ _,by simp [L]⟩,e 2,mem_univ _,by simp +decide [L]⟩
  have good : ∀ i : Fin 4, Cross {i} univ := by unfold Cross; decide
  have nn {p : Prop} [Decidable p] {s : ℝ} (h : 0 ≤ s) : 0 ≤ if p then s else 0 := by
    split <;> simp [h]
  let Q : Cuts (Fin 4) :=
    { w := fun M =>
        (if M = {e 0} then s0 else 0) + (if M = {e 1} then s1 else 0) +
        (if M = {e 2} then s2 else 0) + (if M = {e 3} then s3 else 0) +
        (if M = L then a else 0)
      nn := fun _ => add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (nn h0) (nn h1)) (nn h2)) (nn h3)) (nn ha)
      proper := fun M no => by
        have ne (i : Fin 4) : M ≠ {i} := fun h => no (h.symm ▸ good i)
        have off : M ≠ L := fun h => no (h.symm ▸ proper)
        simp [ne,off] }
  have unique (M) (pos : 0 < Q.w M) (two : M.card = 2) : M = L := by
    have ne (i : Fin 4) : M ≠ {i} := by intro eq; simp [eq] at two
    by_contra off
    simp [Q,ne,off] at pos
  refine ⟨Q,?_,?_⟩
  · by_cases left : 0 ∈ L
    · exact ⟨L,pair,left,fun M p h => .inl (unique M p h)⟩
    exact ⟨Lᶜ,by simp [card_compl,pair],mem_compl.mpr left,
      fun M p h => .inr (congrArg HasCompl.compl (unique M p h))⟩
  · have value (s : Finset (Fin 4)) :
        width Q.w s = (if Cross {e 0} s then s0 else 0) +
          (if Cross {e 1} s then s1 else 0) + (if Cross {e 2} s then s2 else 0) +
          (if Cross {e 3} s then s3 else 0) + (if Cross L s then a else 0) := by
      rw [width,← sum_filter]
      simp [Q,sum_add_distrib,sum_ite_eq',mem_filter]
    have scale : width Q.w univ = s0+s1+s2+s3+a := by simp [value,good,proper]
    refine ⟨by simpa only [add_zero] using scale,?_,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [value,L,Cross]

#print axioms build_profile
end ATG.Geo
