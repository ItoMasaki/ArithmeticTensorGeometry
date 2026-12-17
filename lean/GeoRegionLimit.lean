import GeoRegionDistance

/-! The product constraints are an outer bound on Euclidean cut weights.
A three-spoke star satisfies them strictly in every order, although
its pair distances do not arise from any real inner product space. -/
noncomputable section
namespace ATG.Geo
open Finset

/-- The three leaves have unit pendant mass and the center has none. -/
def threeSpoke : Cuts (Fin 4) where
  w L := if L.card = 1 ∧ 3 ∉ L then 1 else 0
  nn L := by split <;> norm_num
  proper L no := by
    have proper : ∀ M : Finset (Fin 4), M.card = 1 → Cross M univ := by unfold Cross; decide
    exact if_neg (fun h => no (proper L h.1))

theorem threeSpoke_product (e : Equiv.Perm (Fin 4)) :
    8 * (quadMass threeSpoke {e 0,e 1} - quadMass threeSpoke {e 0,e 3}) *
      (quadMass threeSpoke {e 0,e 2} - quadMass threeSpoke {e 0,e 3}) <
      (quadMass threeSpoke {0} + quadMass threeSpoke {1} + quadMass threeSpoke {2} +
        quadMass threeSpoke {3} + 4 * quadMass threeSpoke {e 0,e 3}) ^ 2 := by
  simp +decide [quadMass,threeSpoke,card_compl]
  norm_num

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum of squared distances from a fourth point to three vertices
is minimized at their centroid. -/
theorem region_centroid (u v w z : E) :
    dist u v ^ 2 + dist u w ^ 2 + dist v w ^ 2 +
      ‖(u - z) + (v - z) + (w - z)‖ ^ 2 =
      3 * (dist u z ^ 2 + dist v z ^ 2 + dist w z ^ 2) := by
  simp only [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_comm]
  ring

/-- The three leaf distances are two and the three spoke lengths one.
The centroid identity would force twelve to be at most nine. -/
theorem threeSpoke_not_hilbert (y : Fin 4 → E) :
    ¬ ∀ i j, width threeSpoke.w {i,j} = dist (y i) (y j) := by
  intro pairs
  have bad := region_centroid (y 0) (y 1) (y 2) (y 3)
  obtain ⟨_,a,b,c,d,f,g⟩ := quad_profile threeSpoke (Equiv.refl _)
  simp only [Equiv.refl_apply,pairs] at a b c d f g
  simp +decide [quadMass,threeSpoke,card_compl] at a b c d f g
  rw [a,c,g,f,d,b] at bad
  linarith only [bad,sq_nonneg ‖(y 0 - y 3) + (y 1 - y 3) + (y 2 - y 3)‖]

#print axioms threeSpoke_product
#print axioms region_centroid
#print axioms threeSpoke_not_hilbert
end ATG.Geo
