import GeoAsymData

/-! For one active diagonal, two complementary splits of the unit segment
can attain the global bound. The optimality conditions allow either split
to be clipped to an endpoint and permit zero side capacities. -/
noncomputable section
namespace ATG.Geo
open Finset Real

def asymMass (d : Fin 4 → ℕ) (s : Fin 4 → ℝ) : ℝ :=
  (∑ i, (2:ℝ) ^ ((d i:ℝ) * s i)) + 2

def asymSlope (d : Fin 4 → ℕ) (s : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (d i:ℝ) * (2:ℝ) ^ ((d i:ℝ) * s i) / asymMass d s

/-- Use one score of one bit to account for the two idle branches. -/
private def lineScores (d : Fin 4 → ℕ) (s : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 (fun i => (d i:ℝ) * s i)

private theorem line_scores_mass (d : Fin 4 → ℕ) (s : Fin 4 → ℝ) :
    (∑ i, (2:ℝ) ^ lineScores d s i) = asymMass d s := by
  rw [Fin.sum_univ_succ]
  simp only [lineScores,Fin.cons_zero,Fin.cons_succ,rpow_one,asymMass,add_comm]

theorem asym_log_tangent (d : Fin 4 → ℕ) (s t : Fin 4 → ℝ) :
    log (asymMass d t) / log 2 + ∑ i, asymSlope d t i * (s i - t i) ≤
      log (asymMass d s) / log 2 := by
  have left := gibbs_bits_eq (lineScores d t)
  have right := entropy_bits_le (lineScores d s) (gibbs_bits_mem (lineScores d t))
  rw [line_scores_mass] at left right
  have diff : (∑ i, gibbsBits (lineScores d t) i * lineScores d s i) -
      (∑ i, gibbsBits (lineScores d t) i * lineScores d t i) =
      ∑ i, asymSlope d t i * (s i - t i) := by
    rw [← sum_sub_distrib,Fin.sum_univ_succ]
    simp only [show lineScores d s 0 = lineScores d t 0 from rfl,sub_self,zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [gibbsBits,line_scores_mass]
    simp only [lineScores,Fin.cons_succ,asymSlope]
    ring
  linarith only [left,right,diff]

def asymLineFrame (x y : ℝ) : Fin 6 → ℝ := ![x,1,0,y,0,0]

def asymLineSides (x y : ℝ) : Fin 4 → ℝ := ![x,y,1-x,1-y]

def asymLinePair (x u v : ℝ) : Prop := (x=0 ∨ u≤v) ∧ (x=1 ∨ v≤u)

/-- The unit segment realizes the prescribed splits and has full width one. -/
theorem asym_line_frame {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    FrameValid (asymLineFrame x y) ∧ frameWidth (asymLineFrame x y) = 1 ∧
    asymSides (frameDistance (asymLineFrame x y)) = asymLineSides x y ∧
    frameDistance (asymLineFrame x y) 0 2 = 1 := by
  refine ⟨⟨?_,1,abs_one⟩,?_⟩
  · intro i
    fin_cases i <;> simp [asymLineFrame,abs_of_nonneg hx.1,abs_of_nonneg hy.1,hx.2,hy.2]
  let p := gramFrame (asymLineFrame x y)
  obtain ⟨P,w,d⟩ := gaussian_cuts p
  have pair : cutDistance P 0 1 = x ∧ cutDistance P 0 3 = y ∧
      cutDistance P 1 2 = 1-x ∧ cutDistance P 2 3 = 1-y ∧ cutDistance P 0 2 = 1 := by
    simp only [cutDistance,d,EuclideanSpace.dist_eq,Fin.sum_univ_three,p,gramFrame,asymLineFrame,
      Matrix.cons_val,WithLp.equiv_symm_pi_apply]
    simp [Real.dist_eq,sq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg hy.1,
      abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonneg (sub_nonneg.mpr hy.2),hx.2,hy.2]
  obtain ⟨h01,h03,h12,h23,h02⟩ := pair
  have one : frameWidth (asymLineFrame x y) = 1 := by
    change gaussianWidth univ univ_nonempty p = 1
    rw [← w]
    refine le_antisymm ?_ (h02 ▸ (show cutDistance P 0 2 ≤ width P.w univ from
      width_mono P.w P.nn (subset_univ _)))
    have bound := ((cut_width_interval (cutDistance_data P) _).mp ⟨P,rfl,rfl⟩).2
    simp only [cutWidthUpper,le_min_iff] at bound
    linarith only [bound.1.2,h01,h03,h12,h23]
  refine ⟨one,?_,?_⟩
  · unfold asymSides frameDistance
    simp only [one,div_one]
    unfold cutDistance at h01 h03 h12 h23
    rw [d] at h01 h03 h12 h23
    change ![dist (p 0) (p 1),dist (p 0) (p 3),dist (p 1) (p 2),dist (p 2) (p 3)] = _
    rw [h01,h03,h12,h23]
    rfl
  · rw [frameDistance,one,div_one]
    exact (d 0 2).symm.trans h02

private theorem line_pair_lower {x u v s t : ℝ} (pair : asymLinePair x u v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min u v * (s+t-1) ≤ u * (s-x) + v * (t-(1-x)) := by
  have eq : u*x + v*(1-x) = min u v := by
    rcases pair with ⟨rfl|a,b|b⟩
    · norm_num at b
    · simp [min_eq_right b]
    · simp [b,min_eq_left a]
    · rw [le_antisymm b a,min_self]
      ring
  linarith only [eq,mul_le_mul_of_nonneg_right (min_le_left u v) hs,
    mul_le_mul_of_nonneg_right (min_le_right u v) ht]

private theorem line_threshold {m n R S u a : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : u ≤ R) (hs : u ≤ S) (hu : u ≤ 1)
    (cover : 2 ≤ R + S) (threshold : |m - n| ≤ a) :
    a * (u-1) ≤ m * (R-1) + n * (S-1) := by
  refine (mul_le_mul_of_nonpos_right threshold (sub_nonpos.mpr hu)).trans ?_
  rcases le_total n m with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left cover hn,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left cover hm,
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)]

theorem asym_line_value (d : Fin 4 → ℕ) (k : ℕ) (a : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    asymPrice d k a 0 (frameDistance (asymLineFrame x y)) =
      (k:ℝ) + log (asymMass d (asymLineSides x y)) / log 2 - a := by
  obtain ⟨_,_,s,u⟩ := asym_line_frame hx hy
  rw [asymPrice,s,u,mul_one,zero_mul,add_zero]
  rfl

/-- The two complementary side pairs may have different slopes. The
demand need only cover the absolute difference of the pair minima. -/
theorem asym_line_bound (P : Cuts (Fin 4)) (pos : 0 < width P.w univ)
    (d : Fin 4 → ℕ) (k : ℕ) (a : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (opt : let w := asymSlope d (asymLineSides x y)
           asymLinePair x (w 0) (w 2) ∧ asymLinePair y (w 1) (w 3) ∧
             |min (w 0) (w 2) - min (w 1) (w 3)| ≤ a) :
    asymPrice d k a 0 (frameDistance (asymLineFrame x y)) ≤
      asymPrice d k a 0 (fun i j => cutDistance P i j / width P.w univ) := by
  let D (i j : Fin 4) := cutDistance P i j / width P.w univ
  let s := asymSides D
  let w := asymSlope d (asymLineSides x y)
  have h (i : Fin 4) : 0 ≤ w i := by
    unfold w asymSlope asymMass
    positivity
  have nn (i j) : 0 ≤ D i j := div_nonneg ((cutDistance_data P).nn _ _) pos.le
  have unit : D 0 2 ≤ 1 := (div_le_one pos).mpr (width_mono P.w P.nn (subset_univ _))
  have tri (j : Fin 4) : D 0 2 ≤ D 0 j + D j 2 := by
    unfold D
    rw [← add_div]
    exact div_le_div_of_nonneg_right (cutDistance_triangle P 0 j 2) pos.le
  have flip : D 3 2 = D 2 3 := by
    unfold D
    rw [(cutDistance_data P).symm 3 2]
  obtain ⟨px,py,threshold⟩ := opt
  have first := line_pair_lower px (nn 0 1) (nn 1 2)
  have second := line_pair_lower py (nn 0 3) (nn 2 3)
  have cover : 2 ≤ (D 0 1 + D 1 2) + (D 0 3 + D 2 3) := by
    have total := (normalized_sides P pos).2.1
    rw [Fin.sum_univ_four] at total
    change 2 ≤ D 0 1 + D 0 3 + D 1 2 + D 2 3 at total
    linarith only [total]
  have sum := line_threshold (le_min (h 0) (h 2)) (le_min (h 1) (h 3))
    (tri 1) (flip ▸ tri 3) unit cover threshold
  have lin : a * (D 0 2-1) ≤ ∑ i, w i * (s i - asymLineSides x y i) := by
    rw [Fin.sum_univ_four]
    change _ ≤ w 0 * (D 0 1-x) + w 1 * (D 0 3-y) +
      w 2 * (D 1 2-(1-x)) + w 3 * (D 2 3-(1-y))
    unfold w at sum ⊢
    linarith only [first,second,sum]
  rw [asym_line_value d k a hx hy,asymPrice,zero_mul,add_zero]
  change _ ≤ (k:ℝ) + log (asymMass d s) / log 2 - a * D 0 2
  unfold w at lin
  linarith only [lin,asym_log_tangent d s (asymLineSides x y)]

#print axioms asym_log_tangent
#print axioms asym_line_frame
#print axioms asym_line_value
#print axioms asym_line_bound
end ATG.Geo
