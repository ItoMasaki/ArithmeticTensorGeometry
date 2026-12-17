import GeoRegionData

/-! An existing distribution still works when the new endpoints
are on or above the previous chord. -/
namespace ATG.Geo
open ATG.Partition

def RegionChord.Above (s : RegionChord) (x y : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*s.l+t*s.h ∧ (1-t)*s.L+t*s.H ≤ y

def RegionChord.Refines (a s : RegionChord) : Prop :=
  s.Above a.l a.L ∧ s.Above a.h a.H

theorem RegionRows.refine {s a : RegionChord} {z : Fin 3} {r : ↥cuts → ℝ}
    (rows : RegionRows s z r) (sub : a.Refines s) : RegionRows a z r := by
  obtain ⟨d,hd,single,common,lo,hi⟩ := rows
  have bound (x y : ℝ) (h : s.Above x y) :
      0 ≤ (1-x)*r (orderCuts z).1 + x*r (orderCuts z).2.1 + y*d := by
    obtain ⟨t,ht,ht',rfl,le⟩ := h
    linarith only [mul_nonneg (sub_nonneg.mpr ht') lo,mul_nonneg ht hi,
      mul_le_mul_of_nonneg_right le hd]
  exact ⟨d,hd,single,common,bound _ _ sub.1,bound _ _ sub.2⟩

theorem RegionCover.refine {I D D' : Type} [Fintype I]
    {σ : D → RegionChord} {τ : D' → RegionChord} {A : ↥cuts → I → ℝ} {b : ℝ}
    (cert : RegionCover σ A b) (sub : ∀ j, ∃ i, (τ j).Refines (σ i)) :
    RegionCover τ A b := by
  intro z j
  obtain ⟨i,h⟩ := sub j
  obtain ⟨p,hp,rows⟩ := cert z i
  exact ⟨p,hp,rows.refine h⟩

#print axioms RegionRows.refine
#print axioms RegionCover.refine
end ATG.Geo
