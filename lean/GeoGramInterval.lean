import GeoGramData
import GeoQuadProfile

/-! Prescribing the six distances fixes all proper widths. The remaining
full width ranges between the largest triangle half-perimeter and the
smallest four-cycle half-perimeter. The seven endpoint inequalities
are precisely the nonnegativity conditions on the seven cut masses. -/
noncomputable section
namespace ATG.Geo
open Finset

def cutWidthLower (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  max (max ((D 1 2 + D 1 3 + D 2 3)/2) ((D 0 2 + D 0 3 + D 2 3)/2))
    (max ((D 0 1 + D 0 3 + D 1 3)/2) ((D 0 1 + D 0 2 + D 1 2)/2))

def cutWidthUpper (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  min (min ((D 0 2 + D 1 3 + D 0 3 + D 1 2)/2) ((D 0 1 + D 2 3 + D 0 3 + D 1 2)/2))
    ((D 0 1 + D 2 3 + D 0 2 + D 1 3)/2)

/-- Assign all mass to the canonical orientations. -/
private theorem seven_profile {s0 s1 s2 s3 a b c : ℝ}
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ P : Cuts (Fin 4), Profile P (Equiv.refl _) s0 s1 s2 s3 a b c := by
  let P : Cuts (Fin 4) :=
    { w := fun L =>
        if L = {0} then s0 else if L = {1} then s1 else
        if L = {2} then s2 else if L = {3} then s3 else
        if L = {0,1} then a else if L = {0,2} then b else if L = {0,3} then c else 0
      nn := fun _ => by split_ifs <;> first | assumption | exact le_rfl
      proper := fun L no => by
        have off : L ∉ ATG.Partition.cuts := fun h => no ((ATG.Partition.classify _).mpr (.inl h))
        simp [ATG.Partition.cuts] at off
        simp [off] }
  refine ⟨P,?_⟩
  simpa +decide [quadMass,P] using quad_profile P (Equiv.refl _)

variable {D : Fin 4 → Fin 4 → ℝ}

private theorem six_entries (h : DistanceData D) (P : Cuts (Fin 4))
    (a : cutDistance P 0 1 = D 0 1) (b : cutDistance P 2 3 = D 2 3)
    (c : cutDistance P 0 2 = D 0 2) (d : cutDistance P 1 3 = D 1 3)
    (e : cutDistance P 0 3 = D 0 3) (f : cutDistance P 1 2 = D 1 2) :
    cutDistance P = D := by
  have flip (i j) (eq : cutDistance P j i = D j i) : cutDistance P i j = D i j :=
    ((cutDistance_data P).symm i j).trans (eq.trans (h.symm j i))
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | assumption | apply flip; assumption | rw [(cutDistance_data P).diag,h.diag]

theorem cut_width_interval (h : DistanceData D) (δ : ℝ) :
    (∃ P : Cuts (Fin 4), cutDistance P = D ∧ width P.w univ = δ) ↔
      cutWidthLower D ≤ δ ∧ δ ≤ cutWidthUpper D := by
  simp only [cutWidthLower,cutWidthUpper,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨P,rfl,rfl⟩
    obtain ⟨total,a,b,c,d,e,f⟩ := quad_profile P (Equiv.refl _)
    simp only [Equiv.refl_apply] at total a b c d e f
    unfold cutDistance
    rw [total,a,b,c,d,e,f]
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩,?_⟩
    · linarith only [quadMass_nonneg P {0}]
    · linarith only [quadMass_nonneg P {1}]
    · linarith only [quadMass_nonneg P {2}]
    · linarith only [quadMass_nonneg P {3}]
    · linarith only [quadMass_nonneg P {0,1}]
    · linarith only [quadMass_nonneg P {0,2}]
    · linarith only [quadMass_nonneg P {0,3}]
  · rintro ⟨⟨⟨h0,h1⟩,⟨h2,h3⟩⟩,⟨ha,hb⟩,hc⟩
    obtain ⟨P,total,a,b,c,d,e,f⟩ := seven_profile
      (sub_nonneg.mpr h0) (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
      (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
    refine ⟨P,six_entries h P ?_ ?_ ?_ ?_ ?_ ?_,by rw [total]; ring⟩
    all_goals simp only [Equiv.refl_apply] at a b c d e f
    all_goals simp only [cutDistance,a,b,c,d,e,f]; ring

/-- The twelve comparisons between triangle and cycle lengths are
exactly the triangle inequalities for distinct triples. -/
theorem cut_interval_nonempty (h : DistanceData D) :
    cutWidthLower D ≤ cutWidthUpper D ↔ ∀ i j k, D i k ≤ D i j + D j k := by
  constructor
  · intro le
    obtain ⟨P,eq,_⟩ := (cut_width_interval h _).mpr ⟨le_rfl,le⟩
    rw [← eq]
    exact cutDistance_triangle P
  · intro tri
    simp only [cutWidthLower,max_le_iff]
    simp only [cutWidthUpper,le_min_iff]
    repeat' apply And.intro
    · linarith only [tri 2 0 3,h.symm 2 0]
    · linarith only [tri 1 0 3,h.symm 1 0]
    · linarith only [tri 1 0 2,h.symm 1 0]
    · linarith only [tri 2 1 3,h.symm 2 1]
    · linarith only [tri 0 1 2]
    · linarith only [tri 0 1 3]
    · linarith only [tri 0 2 1,h.symm 2 1]
    · linarith only [tri 1 2 3]
    · linarith only [tri 0 2 3]
    · linarith only [tri 0 3 1,h.symm 3 1]
    · linarith only [tri 0 3 2,h.symm 3 2]
    · linarith only [tri 1 3 2,h.symm 3 2]

#print axioms cut_width_interval
#print axioms cut_interval_nonempty
end ATG.Geo
