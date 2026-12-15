import GeoLineFlat
import GeoMismatch

/-! Revisit the adjacent-interval obstruction using the same placement
and the same two labels. The line evaluation realizes the required price. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real

def stations (i : Fin 3) : ℝ := i.val

private theorem ranges (i : Bool) : width (line stations).w (adjacent i) = 1 := by
  have hs : (adjacent i).Nonempty := by cases i <;> simp [adjacent]
  rw [line_width stations _ hs]
  cases i <;> norm_num [adjacent,stations,sup'_insert,inf'_insert,max_def,min_def]

private theorem span_stations : width (line stations).w univ = 2 := by
  have eq : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [eq,line_width stations _ (by simp)]
  norm_num [stations,sup'_insert,inf'_insert,max_def,min_def]

theorem adjacent_flat :
    ∃ F : Flat adjacent (fun _ => 1) 2,
      F.scale = 2 ∧ F.H = lineValue stations ∧ F.H ≠ adjacentPrice := by
  have pos : 0 < width (line stations).w univ := by rw [span_stations]; norm_num
  have h : ∃ F : Flat adjacent (fun i => width (line stations).w (adjacent i))
      (width (line stations).w univ),
      F.scale = width (line stations).w univ ∧ F.H = lineValue stations :=
    ⟨lineFlat pos adjacent (fun i => by cases i <;> simp [adjacent]),rfl,rfl⟩
  have same : (fun i => width (line stations).w (adjacent i)) = fun _ => 1 := funext ranges
  rw [same,span_stations] at h
  obtain ⟨F,scale,val⟩ := h
  exact ⟨F,scale,val,fun eq => adjacent_not_flat ⟨F,eq⟩⟩

theorem adjacent_example :
    lineValue stations (supply adjacent (fun _ => 2) 0) = 4 ∧
    adjacentPrice (supply adjacent (fun _ => 2) 0) = 2 * bits 5 := by
  obtain ⟨F,hs,hF,_⟩ := adjacent_flat
  constructor
  · rw [← hF,F.on_supply,hs,sumPrice,if_neg (by norm_num : (2:ℝ) ≠ 0)]
    have eq : log 4 / log 2 = 2 := by simpa using bits_pow 2
    norm_num [eq]
  · simpa using adjacent_supply 2 0

#print axioms adjacent_flat
#print axioms adjacent_example
end ATG.Geo
