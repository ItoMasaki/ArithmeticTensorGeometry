import GeoAsymData

/-! Three plane rotations reduce any anchored four-point realization to six
coordinates. The identity rotation handles a vanishing pivot, so repeated
points and lower-dimensional configurations require no rank assumptions. -/
noncomputable section
namespace ATG.Geo

private theorem plane_pivot (x y : ℝ) :
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ c*y - s*x = 0 := by
  rcases (show 0 ≤ x^2 + y^2 by positivity).eq_or_lt with zero | pos
  · have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨1,0,by norm_num,by simp [hy]⟩
  · refine ⟨x / Real.sqrt (x^2+y^2), y / Real.sqrt (x^2+y^2), ?_, by ring⟩
    rw [div_pow,div_pow,← add_div,Real.sq_sqrt pos.le,div_self pos.ne']

private def turnYZ (c s : ℝ) (p : GramPoint) : GramPoint :=
  !₂[p 0,c*p 1 + s*p 2,c*p 2 - s*p 1]

private def turnXY (c s : ℝ) (p : GramPoint) : GramPoint :=
  !₂[c*p 0 + s*p 1,c*p 1 - s*p 0,p 2]

private theorem turnYZ_dist {c s : ℝ} (h : c^2 + s^2 = 1) (p q : GramPoint) :
    dist (turnYZ c s p) (turnYZ c s q) = dist p q := by
  simp only [EuclideanSpace.dist_eq,Fin.sum_univ_three,turnYZ,
    WithLp.equiv_symm_pi_apply,Matrix.cons_val,Real.dist_eq,sq_abs]
  congr 1
  linear_combination ((p 1-q 1)^2 + (p 2-q 2)^2) * h

private theorem turnXY_dist {c s : ℝ} (h : c^2 + s^2 = 1) (p q : GramPoint) :
    dist (turnXY c s p) (turnXY c s q) = dist p q := by
  simp only [EuclideanSpace.dist_eq,Fin.sum_univ_three,turnXY,
    WithLp.equiv_symm_pi_apply,Matrix.cons_val,Real.dist_eq,sq_abs]
  congr 1
  linear_combination ((p 0-q 0)^2 + (p 1-q 1)^2) * h

theorem gram_triangular (p : Fin 4 → GramPoint) (hp : p 0 = 0) :
    ∃ x : Fin 6 → ℝ, ∀ i j, dist (gramFrame x i) (gramFrame x j) = dist (p i) (p j) := by
  obtain ⟨c,s,cs,hz⟩ := plane_pivot (p 1 1) (p 1 2)
  let q (i : Fin 4) := turnYZ c s (p i)
  obtain ⟨d,t,dt,hy⟩ := plane_pivot (q 1 0) (q 1 1)
  let r (i : Fin 4) := turnXY d t (q i)
  obtain ⟨e,u,eu,hw⟩ := plane_pivot (r 2 1) (r 2 2)
  let v (i : Fin 4) := turnYZ e u (r i)
  have v0 : v 0 = 0 := by
    ext j
    fin_cases j <;> simp [v,r,q,turnYZ,turnXY,hp,WithLp.equiv_symm_pi_apply]
  have ry : r 1 1 = 0 := hy
  have rz : r 1 2 = 0 := hz
  have vy : v 1 1 = 0 := by
    change e*r 1 1 + u*r 1 2 = 0
    simp [ry,rz]
  have vz : v 1 2 = 0 := by
    change e*r 1 2 - u*r 1 1 = 0
    simp [ry,rz]
  have vw : v 2 2 = 0 := hw
  let x : Fin 6 → ℝ := ![v 1 0,v 2 0,v 2 1,v 3 0,v 3 1,v 3 2]
  have frame : gramFrame x = v := by
    funext i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [gramFrame,x,v0,vy,vz,vw,WithLp.equiv_symm_pi_apply]
  refine ⟨x, fun i j => ?_⟩
  rw [frame]
  exact (turnYZ_dist eu _ _).trans ((turnXY_dist dt _ _).trans (turnYZ_dist cs _ _))

#print axioms gram_triangular
end ATG.Geo
