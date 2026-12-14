import TwoSite

/-! Integer denominators and grid errors for any radix at least two.
A denotes the integer numerator of the approximant and H the integer
quotient of the grid error. All entropy terms remain measured in bits. -/
noncomputable section
namespace ATG.Radix
open Matrix Finset ATG.Dyadic ATG.Modular ATG.ErrorSpectrum

variable {m n : Type} [Fintype m] [Fintype n]

def scaled (D : ℕ) (A : Matrix m n ℤ) (b : ℕ) : Matrix m n ℝ :=
  ((D:ℝ)^b)⁻¹ • realM A

def perturbed (D : ℕ) (A H : Matrix m n ℤ) (b q : ℕ) : Matrix m n ℝ :=
  scaled D A b + (D:ℝ)^q • realM H

theorem rank_scaled (D : ℕ) (hD : 2 ≤ D) (A : Matrix m n ℤ) (b : ℕ) :
    (scaled D A b).rank = (realM A).rank := by
  classical
  have nz : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have aux (B : Matrix m n ℝ) (t : ℝ) : (t • B).rank ≤ B.rank := by
    simpa using rank_mul_le_right (t • (1 : Matrix m m ℝ)) B
  apply le_antisymm (aux _ _)
  simpa [scaled, smul_smul, nz] using aux (scaled D A b) (D^b)

theorem det_lower [DecidableEq n] (D : ℕ) (hD : 2 ≤ D) (A H : Matrix n n ℤ)
    (b q : ℕ) (hn : (perturbed D A H b q).det ≠ 0) :
    ((Fintype.card n : ℝ)*q - (realM A).rank*(b+(q:ℝ))) * Real.log D ≤
      Real.log |(perturbed D A H b q).det| := by
  have hp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  let Z := A + (D : ℤ)^(b+q) • H
  have clear : perturbed D A H b q = scaled D Z b := by
    ext i j
    simp [perturbed, scaled, Z, realM, pow_add, -zsmul_eq_mul]
    field_simp
    ring
  have eq : (perturbed D A H b q).det =
      ((D:ℝ)^b)⁻¹ ^ Fintype.card n * (Z.det : ℝ) := by
    rw [clear, scaled, det_smul, Int.cast_det]
  rw [eq] at hn ⊢
  have nz : (Z.det : ℝ) ≠ 0 := right_ne_zero_of_mul hn
  have nz' : Z.det ≠ 0 := by exact_mod_cast nz
  have low : ((D : ℝ)^(b+q))^(Fintype.card n - (realM A).rank) ≤ |(Z.det : ℝ)| := by
    have lowInt : ((D:ℤ)^(b+q))^(Fintype.card n - (realM A).rank) ≤ |Z.det| := by
      refine le_of_not_gt fun h => ?_
      exact nz' (Int.eq_zero_of_abs_lt_dvd (divisible A H ((D:ℤ)^(b+q))) h)
    exact_mod_cast lowInt
  have l := Real.log_le_log (by positivity) low
  have sm := rank_le_card_width (realM A)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub sm, Nat.cast_add, Real.log_abs] at l
  rw [Real.log_abs, Real.log_mul (by positivity) nz, Real.log_pow, Real.log_inv, Real.log_pow]
  linarith

/-- For D ≥ 2 the binary penalty dominates the one in radix D. -/
private theorem penalty_price {D : ℕ} (hD : 2 ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1+t) ≤ Real.log (1+t) / Real.log 2 * Real.log D := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have le := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ D by exact_mod_cast hD)
  have hh := Real.log_nonneg (le_add_of_nonneg_right ht)
  calc
    _ = Real.log (1+t) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left le (div_nonneg hh hp.le)

theorem identity_bound [DecidableEq n] (D : ℕ) (hD : 2 ≤ D) (A H : Matrix n n ℤ) (b q : ℕ) (hq : 0 < q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : energy (1 - perturbed D A H b q) ≤ ε^2 * Fintype.card n) :
    rankBound (Fintype.card n) b q ε ≤ (scaled D A b).rank := by
  let B := perturbed D A H b q
  let s := B.rank
  let r : ℝ := Fintype.card n
  let t := ε / Real.sqrt (1-ε^2)
  have ht : 0 ≤ t := by unfold t; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < 1-ε^2 := by nlinarith
  have hs : (1-ε^2) * r ≤ s := by
    dsimp [s,B,r]
    linarith [rank_loss (perturbed D A H b q)]
  have small : energy (1-B) ≤ s * t^2 := by
    apply herr.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hs (sq_nonneg t))
    unfold t
    rw [div_pow, Real.sq_sqrt hpos.le]
    apply le_of_eq
    unfold r
    field_simp
    ring
  obtain ⟨f,g,hf,hg,nz⟩ := minor B
  have upper : Real.log |(B.submatrix f g).det| ≤ (s:ℝ) * Real.log (1+t) := by
    have h := energy_sub ((1 : Matrix n n ℝ).submatrix f g) ((1-B).submatrix f g)
      ht (energy_identity hf g) (by simpa using (energy_restrict _ hf hg).trans small)
    simp only [submatrix_sub, Pi.sub_apply, sub_sub_cancel] at h
    simpa [s] using log_det _ nz (show 0 < 1+t by positivity) h
  have lower := det_lower D hD (A.submatrix f g) (H.submatrix f g) b q nz
  rw [Fintype.card_fin] at lower
  have logpos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have bound : (s:ℝ) * (q - penalty ε) ≤ (realM (A.submatrix f g)).rank * (q + (b:ℝ)) := by
    change ((s:ℝ)*q - (realM (A.submatrix f g)).rank*(b+(q:ℝ))) * Real.log D ≤
      Real.log |(B.submatrix f g).det| at lower
    apply le_of_mul_le_mul_right _ logpos
    change (s:ℝ) * (q - Real.log (1+t) / Real.log 2) * _ ≤ _
    have cost := mul_le_mul_of_nonneg_left (penalty_price hD ht) (Nat.cast_nonneg s)
    linarith only [upper, lower, cost]
  unfold rankBound
  rw [rank_scaled D hD]
  refine max_le (by positivity) ((div_le_iff₀ (by positivity : (0:ℝ) < q + (b:ℝ))).mpr ?_)
  by_cases hp : 0 ≤ (q:ℝ) - penalty ε
  · have hR : ((realM (A.submatrix f g)).rank : ℝ) ≤ (realM A).rank :=
      Nat.cast_le.mpr (subrank (realM A) f g)
    exact (mul_le_mul_of_nonneg_right hs hp).trans (bound.trans
      (mul_le_mul_of_nonneg_right hR (by positivity)))
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpos.le hr)
      (le_of_not_ge hp)) (by positivity)

#print axioms det_lower
#print axioms identity_bound

/-- Both types of error use the same block selection. -/
private theorem good_block {r t : ℕ} {Y : Matrix m n ℝ} (w : Blocks Y r t)
    (Z : Matrix m n ℝ) {ε : ℝ} (herr : energy (Y-Z) ≤ ε^2 * energy Y) :
    ∃ u, energy (1 - Z.submatrix (w.rows u) (w.cols u)) ≤ ε^2 * r := by
  classical
  rw [w.mass] at herr
  let E := Y - Z
  have agg : ∑ u, energy (E.submatrix (w.rows u) (w.cols u)) ≤ energy E := by
    simpa only [Fintype.sum_prod_type, energy, submatrix_apply] using
      sum_restrict w.disjoint (fun p => (E p.2 p.1)^2) (fun _ => sq_nonneg _)
  simp only [E, submatrix_sub, Pi.sub_apply, w.identity] at agg
  by_contra! h
  have lt := sum_lt_sum (s := univ) (fun i _ => (h i).le)
    ⟨⟨0,w.positive⟩, mem_univ _, h _⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
  linarith only [lt.trans_le (agg.trans herr)]

theorem robust_cut_rank (D : ℕ) (hD : 2 ≤ D) {r t : ℕ}
    (Y : Matrix m n ℝ) (w : Blocks Y r t) (A H : Matrix m n ℤ)
    (b q : ℕ) (hq : 0 < q) (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : energy (Y - perturbed D A H b q) ≤ ε^2 * energy Y) :
    rankBound r b q ε ≤ (scaled D A b).rank := by
  obtain ⟨u,hu⟩ := good_block w _ herr
  have h := identity_bound D hD (A.submatrix (w.rows u) (w.cols u))
    (H.submatrix (w.rows u) (w.cols u)) b q hq ε he hlt (by rw [Fintype.card_fin]; exact hu)
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.cast_le.mpr (subrank (scaled D A b) (w.rows u) (w.cols u)))

theorem small_error {ε : ℝ} {b q : ℕ} (he : 0 ≤ ε) (ht : 0 < theta ε b q) :
    ε < 1 := by
  have hb : 0 ≤ beta b q := by unfold beta; positivity
  unfold theta at ht
  have h : alpha ε < 1 := by linarith
  have ha := (Real.log_lt_log_iff (by positivity) (by norm_num : (0:ℝ) < 2)).mp
    ((div_lt_one (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h)
  linarith

theorem two_site (D : ℕ) (hD : 2 ≤ D) {r t b q : ℕ}
    (Y : Matrix m n ℝ) (w : Blocks Y r t) (A H : Matrix m n ℤ)
    (hr : 0 < r) (hq : 0 < q) {ε dist : ℝ} (he : 0 ≤ ε)
    (ht : 0 < theta ε b q) (hd : 0 ≤ dist)
    (herr : energy (Y - perturbed D A H b q) ≤ ε^2 * energy Y) :
    theta ε b q * (logRank dist r - logRank dist (scaled D A b).rank) ≤
      dist * entropy (theta ε b q) (alpha ε) (beta b q) := by
  have lower := robust_cut_rank D hD Y w A H b q hq ε he (small_error he ht) herr
  exact log_rank_gap hr ht (alpha_nonneg he) (by unfold beta; positivity)
    (by unfold theta; ring) hd ((retained he hq ht r).trans lower)

/-- Without a grid error Z may have arbitrary real entries. -/
theorem ordinary {r t : ℕ} (Y Z : Matrix m n ℝ) (w : Blocks Y r t)
    (hr : 0 < r) {ε dist : ℝ} (he : 0 ≤ ε)
    (ht : 0 < 1-alpha ε) (hd : 0 ≤ dist)
    (herr : energy (Y - Z) ≤ ε^2 * energy Y) :
    (1-alpha ε) * (logRank dist r - logRank dist Z.rank) ≤
      dist * entropy (1-alpha ε) (alpha ε) 0 := by
  have ht' : 0 < theta ε 0 1 := by simpa [theta, beta] using ht
  have hlt := small_error he ht'
  have hp : 0 ≤ penalty ε := div_nonneg
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (Real.log_pos (by norm_num)).le
  have nonneg : 0 ≤ (1-ε^2) * r := mul_nonneg (by nlinarith) (by positivity)
  obtain ⟨u,hu⟩ := good_block w _ herr
  have loss := rank_loss (Z.submatrix (w.rows u) (w.cols u))
  rw [Fintype.card_fin] at loss
  have le := Nat.cast_le (α := ℝ) |>.mpr (subrank Z (w.rows u) (w.cols u))
  apply log_rank_gap hr ht (alpha_nonneg he) le_rfl (by ring) hd
  calc
    (1-alpha ε) * r = theta ε 0 1 * r := by simp [theta, beta]
    _ ≤ rankBound r 0 1 ε := retained he (by decide) ht' r
    _ ≤ (1-ε^2) * r := by
      simp only [rankBound, Nat.cast_one, Nat.cast_zero,add_zero,div_one]
      exact max_le nonneg (mul_le_of_le_one_right nonneg (by linarith only [hp]))
    _ ≤ _ := by linarith only [loss, hu, le]

#print axioms robust_cut_rank
#print axioms two_site
#print axioms ordinary
end ATG.Radix
