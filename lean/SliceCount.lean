import SliceUpper

/-! Slice counts and the conversion from a weighted inequality to the
ordinary lower bound. Rational decompositions extend to real scalars
without adding any terms. -/
namespace ATG.Slices
open ATG.ModOrder Finset

def counts {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    {R : Type} [Semiring R] (X : Key A → R) : Set ℕ :=
  {r | ∃ (J : ι → Type) (_ : ∀ j, Fintype (J j)), HasSlices X J ∧
    (∑ j, Fintype.card (J j)) = r}

theorem min_le_total {ι : Type} [Fintype ι] [Nonempty ι] (D r : ι → ℕ)
    (hD : ∀ i, 0 < D i) (h : 1 ≤ ∑ i, (r i : ℝ) / (D i : ℝ)) :
    (Finset.univ.inf' Finset.univ_nonempty D) ≤ ∑ i, r i := by
  let m := univ.inf' univ_nonempty D
  have hm : 0 < m := (lt_inf'_iff univ_nonempty).mpr fun i _ => hD i
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have bound : 1 ≤ (∑ i, (r i : ℝ)) / (m : ℝ) := by
    rw [div_eq_mul_inv,sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine h.trans (sum_le_sum fun i hi => div_le_div_of_nonneg_left (by positivity) hm' ?_)
    exact_mod_cast (inf'_le D hi : m ≤ D i)
  rw [le_div_iff₀ hm',one_mul] at bound
  exact_mod_cast bound

theorem HasSlices.real {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    {X : Tensor A} {J : ι → Type} [∀ i, Fintype (J i)] (h : HasSlices X J) :
    HasSlices (fun x => (X x : ℝ)) J := by
  obtain ⟨f,g,hg,hX⟩ := h
  refine ⟨fun i j a => (f i j a : ℝ),fun i j x => (g i j x : ℝ),?_,?_⟩
  · intro i j x c
    simp only [hg]
  · intro x
    simp only [hX,Rat.cast_sum,Rat.cast_mul]

#print axioms min_le_total
#print axioms HasSlices.real
end ATG.Slices
