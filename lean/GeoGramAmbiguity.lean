import GeoGramWidths
import GeoGramExamples

/-! For the unit regular tetrahedron metric the total cut width can
range from 3/2 to 2, with every proper width fixed. -/
noncomputable section
namespace ATG.Geo
open Finset

/-- Each singleton gets weight t and each unordered balanced cut
gets 1/2 - t, shared equally between its two orientations. -/
def equidistantCuts (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1/2) : Cuts (Fin 4) where
  w L := if L.card = 1 then t else if L.card = 2 then (1/2-t)/2 else 0
  nn L := by split_ifs <;> linarith
  proper L no := by
    have proper : ∀ M : Finset (Fin 4), M.card = 1 ∨ M.card = 2 → Cross M univ := by
      unfold Cross
      decide
    obtain ⟨one,two⟩ := not_or.mp (mt (proper L) no)
    simp [one,two]

theorem equidistant_widths (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1/2) :
    width (equidistantCuts t lo hi).w univ = 3/2 + t ∧
      ∀ i j, i ≠ j → cutDistance (equidistantCuts t lo hi) i j = 1 := by
  have profile (e : Equiv.Perm (Fin 4)) :=
    quad_profile (equidistantCuts t lo hi) e
  constructor
  · have total := (profile (Equiv.refl _)).total
    rw [total]
    simp +decide [quadMass,equidistantCuts,card_compl]
    ring
  intro i j ne
  let p := Equiv.swap (0 : Fin 4) i
  have first : p 0 = i := Equiv.swap_apply_left _ _
  have diff : i ≠ p 1 := by rw [← first]; exact p.injective.ne (by decide)
  let e := p.trans (Equiv.swap (p 1) j)
  have li : e 0 = i := by simp only [e,Equiv.trans_apply,first,Equiv.swap_apply_of_ne_of_ne diff ne]
  have lj : e 1 = j := Equiv.swap_apply_left _ _
  unfold cutDistance
  rw [← li,← lj,(profile e).d01]
  simp +decide [quadMass,equidistantCuts,card_compl]
  ring

theorem equidistant_interval (w : ℝ) :
    (∃ P : Cuts (Fin 4), width P.w univ = w ∧
      ∀ i j, i ≠ j → cutDistance P i j = 1) ↔ 3/2 ≤ w ∧ w ≤ 2 := by
  constructor
  · rintro ⟨P,rfl,one⟩
    obtain ⟨total,a,b,c,d,f,g⟩ := quad_profile P (Equiv.refl _)
    unfold cutDistance at one
    simp +decide [one] at total a b c d f g
    have nn := quadMass_nonneg P
    constructor
    · linarith only [total,a,b,c,d,f,g,nn {0},nn {1},nn {2},nn {3}]
    · linarith only [total,a,b,c,d,f,g,nn {0,1},nn {0,2},nn {0,3}]
  · rintro ⟨lo,hi⟩
    obtain ⟨total,one⟩ := equidistant_widths (w-3/2) (by linarith) (by linarith)
    exact ⟨_,by rw [total]; ring,one⟩

/-- The endpoints agree on all proper supports and have identical
positive definite Gram data, but their full widths differ by 1/2. -/
theorem unit_width_ambiguity :
    ∃ P Q : Cuts (Fin 4), (∀ i j, i ≠ j → cutDistance P i j = 1) ∧
      (∀ s, s ≠ univ → width P.w s = width Q.w s) ∧
      distanceGram (cutDistance P) = distanceGram (cutDistance Q) ∧
      (distanceGram (cutDistance P)).PosSemidef ∧
      (distanceGram (cutDistance P)).det = 1/2 ∧
      width P.w univ = 2 ∧ width Q.w univ = 3/2 := by
  obtain ⟨P,hp,p⟩ := (equidistant_interval 2).mpr (by norm_num)
  obtain ⟨Q,hq,q⟩ := (equidistant_interval (3/2)).mpr (by norm_num)
  have same : ∀ i j, cutDistance P i j = cutDistance Q i j := by
    intro i j
    by_cases eq : i = j
    · subst j
      rw [(cutDistance_data P).diag,(cutDistance_data Q).diag]
    · rw [p i j eq,q i j eq]
  have det := equidistant_gram_det (cutDistance_data P).diag p
  exact ⟨P,Q,p,cut_proper_widths same,congrArg distanceGram (funext fun i => funext (same i)),
    (cut_gram_iff P).mpr (by rw [det]; norm_num),det,hp,hq⟩

#print axioms unit_width_ambiguity
#print axioms equidistant_widths
#print axioms equidistant_interval
end ATG.Geo
