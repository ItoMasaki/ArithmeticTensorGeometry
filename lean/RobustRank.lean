import Dyadic
import Frobenius

/-!
Finite cut-rank estimate for the real flattening of a dyadic matrix.
A is the integer numerator of Z. H is the integer quotient G/2^q.
-/
noncomputable section
namespace ATG.Dyadic
open Matrix Finset

def penalty (ε : ℝ) := Real.log (1 + ε / Real.sqrt (1-ε^2)) / Real.log 2

def rankBound (r b q : ℕ) (ε : ℝ) : ℝ :=
  max 0 ((1-ε^2) * r * (q - penalty ε) / (q + (b:ℝ)))

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem identity_bound (A H : Matrix n n ℤ) (b q : ℕ) (hq : 0 < q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : energy (1 - perturbed A H b q) ≤ ε^2 * Fintype.card n) :
    rankBound (Fintype.card n) b q ε ≤ (scaled A b).rank := by
  let B := perturbed A H b q
  let s := B.rank
  let r : ℝ := Fintype.card n
  let t := ε / Real.sqrt (1-ε^2)
  have ht : 0 ≤ t := by unfold t; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < 1-ε^2 := by nlinarith
  have hs : (1-ε^2) * r ≤ s := by
    dsimp [s,B,r]
    linarith [rank_loss (perturbed A H b q)]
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
  have lower := det_lower (A.submatrix f g) (H.submatrix f g) b q nz
  rw [Fintype.card_fin] at lower
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bound : (s:ℝ) * (q - penalty ε) ≤ (realM (A.submatrix f g)).rank * (q + (b:ℝ)) := by
    change ((s:ℝ)*q - (realM (A.submatrix f g)).rank*(b+(q:ℝ))) * Real.log 2 ≤
      Real.log |(B.submatrix f g).det| at lower
    apply le_of_mul_le_mul_right _ logpos
    change (s:ℝ) * (q - Real.log (1+t) / Real.log 2) * _ ≤ _
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ logpos.ne']
    linarith
  unfold rankBound
  rw [rank_scaled]
  refine max_le (by positivity) ((div_le_iff₀ (by positivity : (0:ℝ) < q + (b:ℝ))).mpr ?_)
  by_cases hp : 0 ≤ (q:ℝ) - penalty ε
  · have hR : ((realM (A.submatrix f g)).rank : ℝ) ≤ (realM A).rank :=
      Nat.cast_le.mpr (subrank (realM A) f g)
    exact (mul_le_mul_of_nonneg_right hs hp).trans (bound.trans
      (mul_le_mul_of_nonneg_right hR (by positivity)))
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpos.le hr)
      (le_of_not_ge hp)) (by positivity)

#print axioms identity_bound


omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem perturbed_eq (A H : Matrix m n ℤ) (b q : ℕ) :
    perturbed A H b q = scaled A b + (2:ℝ)^q • realM H := by
  ext i j
  simp [perturbed, scaled, realM, pow_add]
  field_simp
  ring

omit [DecidableEq n] in
theorem selected_bound {r : ℕ} (A H : Matrix m n ℤ) (b q : ℕ) (hq : 0 < q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1) (f : Fin r → m) (g : Fin r → n)
    (herr : energy (1 - perturbed (A.submatrix f g) (H.submatrix f g) b q) ≤ ε^2 * r) :
    rankBound r b q ε ≤ (scaled A b).rank := by
  have h := identity_bound (A.submatrix f g) (H.submatrix f g) b q hq ε he hlt
    (by simpa using herr)
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.cast_le.mpr (subrank (scaled A b) f g))

/-- Blocks need only be disjoint as sets of entries. -/
structure Blocks (Y : Matrix m n ℝ) (r t : ℕ) where
  positive : 0 < t
  rows : Fin t → Fin r → m
  cols : Fin t → Fin r → n
  disjoint : Function.Injective (fun p : Fin t × Fin r × Fin r =>
    (cols p.1 p.2.1, rows p.1 p.2.2))
  identity : ∀ u, Y.submatrix (rows u) (cols u) = 1
  mass : energy Y = (t:ℝ)*r

omit [DecidableEq n] in
theorem robust_cut_rank {r t : ℕ} (Y : Matrix m n ℝ) (w : Blocks Y r t)
    (A H : Matrix m n ℤ) (b q : ℕ) (hq : 0 < q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : energy (Y - (scaled A b + (2:ℝ)^q • realM H)) ≤ ε^2 * energy Y) :
    rankBound r b q ε ≤ (scaled A b).rank := by
  classical
  rw [← perturbed_eq, w.mass] at herr
  let E := Y - perturbed A H b q
  have agg : ∑ u, energy (E.submatrix (w.rows u) (w.cols u)) ≤ energy E := by
    simpa only [Fintype.sum_prod_type, energy, submatrix_apply] using
      sum_restrict w.disjoint (fun p => (E p.2 p.1)^2) (fun _ => sq_nonneg _)
  have good : ∃ u, energy (E.submatrix (w.rows u) (w.cols u)) ≤ ε^2 * r := by
    by_contra! h
    have lt := sum_lt_sum (s := univ) (fun i _ => (h i).le)
      ⟨⟨0,w.positive⟩, mem_univ _, h _⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
    linarith [lt.trans_le (agg.trans herr)]
  obtain ⟨u,hu⟩ := good
  apply selected_bound A H b q hq ε he hlt (w.rows u) (w.cols u)
  unfold E at hu
  simp only [submatrix_sub, Pi.sub_apply, w.identity] at hu
  exact hu

#print axioms robust_cut_rank
end ATG.Dyadic
