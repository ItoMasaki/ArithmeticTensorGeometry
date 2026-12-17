import GeoAsymData

/-! When two opposite sides are sufficiently cheap, one balanced cut
minimizes the supply price and maximizes both diagonal distances. -/
noncomputable section
namespace ATG.Geo
open Real Finset

def splitMargin (d : Fin 4 → ℕ) (k : ℕ) (a b : ℝ) : ℝ :=
  (k:ℝ) + log ((2:ℝ) ^ d 0 + (2:ℝ) ^ d 3 + 4) / log 2 - (a+b)

private theorem split_tangent (d : ℕ) (x y : ℝ) :
    (2:ℝ) ^ ((d:ℝ) * y) * (log 2 * d * (x-y) + 1) ≤ (2:ℝ) ^ ((d:ℝ) * x) := by
  simp only [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

private theorem split_mass (s : Fin 4 → ℝ) (lo : ∀ i, 0 ≤ s i) (hi : ∀ i, s i ≤ 1)
    (cover : 2 ≤ ∑ i, s i) (d : Fin 4 → ℕ)
    (hd : max (d 0 * 2 ^ d 0) (d 3 * 2 ^ d 3) ≤ min (d 1) (d 2)) :
    (2:ℝ) ^ d 0 + (2:ℝ) ^ d 3 + 4 ≤ (∑ i, (2:ℝ) ^ ((d i:ℝ) * s i)) + 2 := by
  let c := min (d 1) (d 2)
  have pos : 0 ≤ log 2 := log_nonneg (by norm_num)
  have paid (i : Fin 4) (h : d i * 2 ^ d i ≤ c) :
      (2:ℝ) ^ d i + log 2 * c * (s i - 1) ≤ (2:ℝ) ^ ((d i:ℝ) * s i) := by
    have slope : (d i:ℝ) * (2:ℝ) ^ d i ≤ c := by exact_mod_cast h
    have lin := split_tangent (d i) (s i) 1
    rw [mul_one,rpow_natCast] at lin
    linarith only [lin,mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left slope pos)
      (sub_nonpos.mpr (hi i))]
  have idle (i : Fin 4) (h : c ≤ d i) :
      1 + log 2 * c * s i ≤ (2:ℝ) ^ ((d i:ℝ) * s i) := by
    have lin := split_tangent (d i) (s i) 0
    rw [mul_zero,rpow_zero,one_mul,sub_zero] at lin
    linarith only [lin,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) pos) (lo i)]
  rw [Fin.sum_univ_four] at cover ⊢
  linarith only [paid 0 (le_of_max_le_left hd),paid 3 (le_of_max_le_right hd),
    idle 1 (min_le_left _ _),idle 2 (min_le_right _ _),
    mul_le_mul_of_nonneg_left cover (mul_nonneg pos (Nat.cast_nonneg (α := ℝ) c))]

/-- Swapping sites 1 and 3 exchanges the two pairs of opposite sides. -/
def splitFlip {α : Type} (v : Fin 4 → α) : Fin 4 → α := ![v 1,v 0,v 3,v 2]

private theorem split_price (P : Cuts (Fin 4)) (pos : 0 < width P.w univ)
    (d e : Fin 4 → ℕ) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (mass : (2:ℝ) ^ e 0 + (2:ℝ) ^ e 3 + 4 ≤
      (∑ i, (2:ℝ) ^ ((d i:ℝ) * normalizedSides P i)) + 2) :
    splitMargin e k a b ≤ asymPrice d k a b (fun i j => cutDistance P i j / width P.w univ) := by
  have le (i j : Fin 4) : cutDistance P i j / width P.w univ ≤ 1 :=
    (div_le_one pos).mpr (width_mono P.w P.nn (subset_univ _))
  have price := div_le_div_of_nonneg_right (log_le_log (by positivity) mass)
    (log_pos (by norm_num : (1:ℝ) < 2)).le
  unfold splitMargin asymPrice
  refine sub_le_sub (add_le_add_left ?_ _) (add_le_add (mul_le_of_le_one_right ha (le 0 2))
    (mul_le_of_le_one_right hb (le 1 3)))
  rw [Fin.sum_univ_four] at price ⊢
  exact price

private theorem split_hi (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) (i : Fin 4) :
    normalizedSides P i ≤ 1 := by
  have le (i j : Fin 4) : cutDistance P i j / width P.w univ ≤ 1 :=
    (div_le_one pos).mpr (width_mono P.w P.nn (subset_univ _))
  fin_cases i <;> exact le _ _

theorem asym_split_bound (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) (d : Fin 4 → ℕ)
    (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : max (d 0 * 2 ^ d 0) (d 3 * 2 ^ d 3) ≤ min (d 1) (d 2)) :
    splitMargin d k a b ≤ asymPrice d k a b (fun i j => cutDistance P i j / width P.w univ) := by
  obtain ⟨lo,cover,_⟩ := normalized_sides P pos
  exact split_price P pos d d k ha hb (split_mass _ lo (split_hi P pos) cover d hd)

theorem asym_split_reverse_bound (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) (d : Fin 4 → ℕ)
    (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : max (d 1 * 2 ^ d 1) (d 2 * 2 ^ d 2) ≤ min (d 0) (d 3)) :
    splitMargin (splitFlip d) k a b ≤
      asymPrice d k a b (fun i j => cutDistance P i j / width P.w univ) := by
  obtain ⟨lo,cover,_⟩ := normalized_sides P pos
  have lo' (i : Fin 4) : 0 ≤ splitFlip (normalizedSides P) i := by
    fin_cases i <;> simp only [splitFlip,Matrix.cons_val] <;> apply lo
  have hi' (i : Fin 4) : splitFlip (normalizedSides P) i ≤ 1 := by
    fin_cases i <;> simp only [splitFlip,Matrix.cons_val] <;> apply split_hi P pos
  have cover' : 2 ≤ ∑ i, splitFlip (normalizedSides P) i := by
    simp only [Fin.sum_univ_four,splitFlip,Matrix.cons_val] at cover ⊢
    linarith only [cover]
  apply split_price P pos d _ k ha hb
  have alt := split_mass _ lo' hi' cover' (splitFlip d) hd
  simp only [Fin.sum_univ_four,splitFlip,Matrix.cons_val] at alt ⊢
  linarith only [alt]

def splitFrame : Fin 6 → ℝ := ![1,1,0,0,0,0]

def splitFrameRev : Fin 6 → ℝ := ![0,1,0,1,0,0]

private theorem split_witness (x : Fin 6 → ℝ) (d e : Fin 4 → ℕ) (k : ℕ) (a b : ℝ)
    (h : (x = splitFrame ∧ e = d) ∨ (x = splitFrameRev ∧ e = splitFlip d)) :
    FrameValid x ∧ frameWidth x = 1 ∧ asymPrice d k a b (frameDistance x) = splitMargin e k a b := by
  have one : frameWidth x = 1 := by
    obtain ⟨P,w,pairs⟩ := gaussian_cuts (gramFrame x)
    have bounds := (cut_width_interval (cutDistance_data P) _).mp ⟨P,rfl,rfl⟩
    rw [w _ univ_nonempty] at bounds
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    all_goals
      simp only [cutWidthLower,cutWidthUpper,cutDistance,pairs,EuclideanSpace.dist_eq,
        Fin.sum_univ_three,gramFrame,splitFrame,splitFrameRev,Matrix.cons_val,
        WithLp.equiv_symm_pi_apply,Real.dist_eq] at bounds
      norm_num at bounds
      exact le_antisymm bounds.2 bounds.1
  refine ⟨⟨?_,⟨1,?_⟩⟩,one,?_⟩
  · intro i
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> fin_cases i <;>
      norm_num [splitFrame,splitFrameRev,Matrix.cons_val]
  · rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num [splitFrame,splitFrameRev]
  · simp only [asymPrice,splitMargin,frameDistance,one,div_one,Fin.sum_univ_four,asymSides]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp only [EuclideanSpace.dist_eq,Fin.sum_univ_three,gramFrame,splitFrame,splitFrameRev,
        splitFlip,Matrix.cons_val,WithLp.equiv_symm_pi_apply,Real.dist_eq]
      norm_num [rpow_natCast]
      ring_nf

theorem asym_split_witness (d : Fin 4 → ℕ) (k : ℕ) (a b : ℝ) :
    FrameValid splitFrame ∧ frameWidth splitFrame = 1 ∧
      asymPrice d k a b (frameDistance splitFrame) = splitMargin d k a b :=
  split_witness _ d d k a b (.inl ⟨rfl,rfl⟩)

theorem asym_split_reverse_witness (d : Fin 4 → ℕ) (k : ℕ) (a b : ℝ) :
    FrameValid splitFrameRev ∧ frameWidth splitFrameRev = 1 ∧
      asymPrice d k a b (frameDistance splitFrameRev) = splitMargin (splitFlip d) k a b :=
  split_witness _ d _ k a b (.inr ⟨rfl,rfl⟩)

#print axioms asym_split_bound
#print axioms asym_split_reverse_bound
#print axioms asym_split_witness
#print axioms asym_split_reverse_witness
end ATG.Geo
