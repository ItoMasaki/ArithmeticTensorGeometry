import GeoFourGap
import GeoHilbert

/-! The Hamming square is outside the class of real inner product
placements. Both other vertices would have to be the midpoint of 02. -/
namespace ATG.Geo.Clifford

theorem square_not_hilbert {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E) : ¬ ∀ i j, width square.w {i,j} = dist (p i) (p j) := by
  intro h
  have d02 : dist (p 0) (p 2) = 2 := (h 0 2).symm.trans (square_edge 4)
  have d13 : dist (p 1) (p 3) = 2 := (h 1 3).symm.trans (square_edge 5)
  have midpoint (v : Fin 4) (a : dist (p 0) (p v) = 1) (b : dist (p 2) (p v) = 1) :
      (p 0 - p v) + (p 2 - p v) = 0 := by
    have law := parallelogram_law_with_norm ℝ (p 0 - p v) (p 2 - p v)
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,d02,← dist_eq_norm,a,← dist_eq_norm,b] at law
    apply norm_eq_zero.mp
    nlinarith
  have e1 := midpoint 1 ((h 0 1).symm.trans (square_edge 0))
    ((dist_comm _ _).trans ((h 1 2).symm.trans (square_edge 2)))
  have e3 := midpoint 3 ((h 0 3).symm.trans (square_edge 1)) ((h 2 3).symm.trans (square_edge 3))
  have zero : (2 : ℝ) • (p 1 - p 3) = 0 := by
    rw [two_smul]
    calc
      _ = ((p 0 - p 3) + (p 2 - p 3)) - ((p 0 - p 1) + (p 2 - p 1)) := by abel
      _ = 0 := by rw [e3,e1,sub_self]
  have bad := congrArg norm zero
  rw [norm_smul,← dist_eq_norm,d13] at bad
  norm_num at bad

#print axioms square_not_hilbert
end ATG.Geo.Clifford
