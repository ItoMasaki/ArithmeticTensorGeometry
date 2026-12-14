import RobustRank

/-! Integer checks for a single selected identity block and the full residual. -/
namespace ATG.Dyadic
open Matrix Finset
variable {m n r : ℕ}

def massInt (D : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  ((List.finRange n).map fun j => ((List.finRange m).map fun i => (D i j)^2).sum).sum

def residual (Y A H : Matrix (Fin m) (Fin n) ℤ) (b q : ℕ) :=
  (2:ℤ)^b • Y - (A + (2:ℤ)^(b+q) • H)

theorem cast_mass (D : Matrix (Fin m) (Fin n) ℤ) :
    (massInt D : ℝ) = energy (realM D) := by
  have h (k : ℕ) (f : Fin k → ℤ) : ((List.finRange k).map f).sum = ∑ i, f i := by
    rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  simp [massInt, h, energy, realM]

theorem residual_mass (Y A H : Matrix (Fin m) (Fin n) ℤ) (b q : ℕ) :
    (massInt (residual Y A H b q) : ℝ) =
      ((2:ℝ)^b)^2 * energy (realM Y - perturbed A H b q) := by
  rw [cast_mass]
  simp only [energy, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp [residual,realM,perturbed,scaled]
  field_simp
  ring

theorem replay (Y A H : Matrix (Fin m) (Fin n) ℤ) (b q : ℕ) (N D : ℕ)
    (f : Fin r → Fin m) (g : Fin r → Fin n)
    (hq : 0 < q) (small : N < D)
    (num : massInt (residual Y A H b q) = N)
    (den : ((2:ℤ)^b)^2 * massInt Y = D)
    (good : massInt (residual 1 (A.submatrix f g) (H.submatrix f g) b q) * D ≤
      (N:ℤ)*r*((2:ℤ)^b)^2) :
    energy (realM Y - (scaled A b + (2:ℝ)^q • realM H)) = (N:ℝ)/D * energy (realM Y) ∧
    rankBound r b q (Real.sqrt ((N:ℝ)/D)) ≤ (scaled A b).rank := by
  have hd : (N:ℝ) < D := by exact_mod_cast small
  have pos : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hd
  constructor
  · rw [← perturbed_eq]
    have h := congrArg (Int.cast : ℤ → ℝ) num
    have d := congrArg (Int.cast : ℤ → ℝ) den
    push_cast at h d
    rw [residual_mass] at h
    rw [cast_mass] at d
    apply mul_left_cancel₀ (show ((2:ℝ)^b)^2 ≠ 0 by positivity)
    rw [h, div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff pos.ne']
    rw [← d]
    ring
  · apply selected_bound A H b q hq _ (by positivity) _ f g
    · have h := (Int.cast_le (R := ℝ)).mpr good
      push_cast at h
      rw [residual_mass, show realM (1 : Matrix (Fin r) (Fin r) ℤ) = 1 by
        ext i j; simp [realM, one_apply]] at h
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ pos]
      apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^b)^2 by positivity)
      linarith
    · exact Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using (div_lt_one pos).mpr hd)

#print axioms replay

/-- Use a rational upper bound U/V for the square-root term to avoid
    rounding a numerical logarithm up to the next integer. -/
theorem integral_bound {k b q N D U V : ℕ}
    (hq : 0 < q) (small : N < D) (hv : 0 < V)
    (ht : N * V^2 ≤ (D - N) * U^2)
    (hk : k * D * V * (q+b) + (D-N)*r*2*U < (D-N)*r*q*V)
    (h : rankBound r b q (Real.sqrt ((N:ℝ)/D)) ≤ (m:ℝ)) : k < m := by
  have hs : (N:ℝ) < D := by exact_mod_cast small
  have hd : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hs
  have hv' : (0:ℝ) < V := by exact_mod_cast hv
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let e := Real.sqrt ((N:ℝ)/D)
  have he : e^2 = (N:ℝ)/D := Real.sq_sqrt (by positivity)
  have hp : 0 < 1-e^2 := by rw [he]; exact sub_pos.mpr ((div_lt_one hd).mpr hs)
  have t : e / Real.sqrt (1-e^2) ≤ (U:ℝ)/V := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt hp.le, he, div_pow, div_le_iff₀ (by rw [← he]; exact hp)]
    have ht' : (N:ℝ)*V^2 ≤ (D-N:ℝ)*U^2 := by
      rw [← Nat.cast_sub small.le]
      exact_mod_cast ht
    field_simp
    rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_comm ((N:ℝ)/D), mul_assoc, div_mul_cancel₀ _ hd.ne']
    linarith only [ht']
  have hlog : 1/2 ≤ Real.log 2 := by
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have hpen : penalty e ≤ 2 * (U:ℝ)/V := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + e / Real.sqrt (1-e^2) by
      unfold e; positivity)
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (U:ℝ)/V by positivity)]
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine lt_of_lt_of_le ?_ h
  apply lt_max_of_lt_right
  apply (lt_div_iff₀ (by positivity : 0 < (q:ℝ)+b)).mpr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hpen _)
    (mul_nonneg hp.le (Nat.cast_nonneg r)))
  rw [he]
  have hk' := (Nat.cast_lt (α := ℝ)).mpr hk
  push_cast [Nat.cast_sub small.le] at hk'
  field_simp
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hk']

#print axioms integral_bound
end ATG.Dyadic
