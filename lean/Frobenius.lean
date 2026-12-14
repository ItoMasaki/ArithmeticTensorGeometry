import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Rank stability and determinant bounds from the Gram matrix. -/
noncomputable section
namespace ATG.Dyadic
open Matrix Finset
variable {m n : Type} [Fintype m] [Fintype n]

def energy (A : Matrix m n ℝ) := ∑ j, ∑ i, (A i j)^2

theorem energy_trace (A : Matrix m n ℝ) : energy A = (Aᴴ * A).trace := by
  simp [energy, Matrix.trace, mul_apply, sq]

variable [DecidableEq n]

private theorem energy_unitary (A : Matrix n n ℝ) (U : Matrix.unitaryGroup n ℝ) :
    energy (A * (U : Matrix n n ℝ)) = energy A := by
  rw [energy_trace, energy_trace, conjTranspose_mul, mul_assoc,
    ← mul_assoc Aᴴ, trace_mul_comm, mul_assoc, show (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᴴ = 1 from
      mem_unitaryGroup_iff.mp U.property, mul_one]

theorem rank_loss (B : Matrix n n ℝ) :
    (Fintype.card n : ℝ) ≤ (B.rank : ℝ) + energy (1 - B) := by
  classical
  let h := (posSemidef_conjTranspose_mul_self B).isHermitian
  let U : Matrix n n ℝ := h.eigenvectorUnitary
  have diagB : (B*U)ᴴ * (B*U) = diagonal h.eigenvalues := by
    rw [conjTranspose_mul, ← mul_assoc, mul_assoc _ Bᴴ]
    simpa [U] using h.star_mul_self_mul_eq_diagonal
  have diagU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have each (j : n) :
      (1 : ℝ) ≤ (if h.eigenvalues j ≠ 0 then 1 else 0) +
        ∑ i, (((1 - B) * U) i j)^2 := by
    by_cases hj : h.eigenvalues j = 0
    · have zero := congrArg (fun M : Matrix n n ℝ => M j j) diagB
      simp only [mul_apply, conjTranspose_apply, star_trivial, diagonal_apply_eq, hj] at zero
      have z (i : n) : (B * U) i j = 0 :=
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => mul_self_nonneg _)).mp zero i (mem_univ _))
      have unit := congrArg (fun M : Matrix n n ℝ => M j j) diagU
      simp only [mul_apply, conjTranspose_apply, star_trivial, one_apply_eq] at unit
      simp [hj, sub_mul, z, sq, unit]
    · simp only [if_pos hj, le_add_iff_nonneg_right]
      exact sum_nonneg fun _ _ => sq_nonneg _
  have est := sum_le_sum (s := univ) (fun j _ => each j)
  have count : (∑ j, if h.eigenvalues j ≠ 0 then (1:ℝ) else 0) = B.rank := by
    rw [← rank_conjTranspose_mul_self B, h.rank_eq_card_non_zero_eigs]
    rw [Fintype.card_subtype, ← Finset.sum_filter]
    simp
  rw [sum_add_distrib, count] at est
  rw [← energy_unitary (1-B) h.eigenvectorUnitary]
  simpa [energy,U] using est

private theorem eig_sum (A : Matrix n n ℝ) (h : A.IsHermitian) :
    ∑ i, h.eigenvalues i = A.trace := by
  have t := congrArg Matrix.trace h.star_mul_self_mul_eq_diagonal
  rw [trace_mul_cycle, mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property,
    one_mul, trace_diagonal] at t
  simpa using t.symm

/-- AM-GM on the squared singular values, in logarithmic form. -/
theorem log_det (A : Matrix n n ℝ) (hn : A.det ≠ 0) {u : ℝ} (hu : 0 < u)
    (bound : energy A ≤ Fintype.card n * u^2) :
    Real.log |A.det| ≤ Fintype.card n * Real.log u := by
  let h := posSemidef_conjTranspose_mul_self A
  let v := h.isHermitian.eigenvalues
  have eq : ∏ i, v i = |A.det|^2 := by
    simpa [det_mul, sq, v] using h.isHermitian.det_eq_prod_eigenvalues.symm
  have nz : ∀ i ∈ (univ : Finset n), v i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by rw [eq]; positivity)
  have su : ∑ i, v i ≤ Fintype.card n * u^2 := by
    rw [energy_trace] at bound
    exact (eig_sum _ h.isHermitian).trans_le bound
  have each (i : n) (hi : i ∈ univ) :
      Real.log (v i) - 2 * Real.log u ≤ v i / u^2 - 1 := by
    have hv : 0 < v i := lt_of_le_of_ne (h.eigenvalues_nonneg i) (nz i hi).symm
    have t := Real.log_le_sub_one_of_pos (show 0 < v i / u^2 by positivity)
    rw [Real.log_div hv.ne' (by positivity), Real.log_pow] at t
    simpa using t
  have t := Finset.sum_le_sum each
  rw [sum_sub_distrib, sum_sub_distrib, ← Real.log_prod _ _ nz, eq,
    Real.log_pow, ← Finset.sum_div, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul] at t
  have small := (div_le_iff₀ (show 0 < u^2 by positivity)).mpr su
  norm_num at t
  rw [Real.log_abs]
  linarith

theorem sum_restrict {k : Type} [Fintype k] {f : k → n} (hf : Function.Injective f)
    (v : n → ℝ) (hv : ∀ i, 0 ≤ v i) : ∑ i, v (f i) ≤ ∑ i, v i := by
  rw [← sum_image hf.injOn]
  exact sum_le_univ_sum_of_nonneg hv

theorem energy_restrict {k : Type} [Fintype k] (A : Matrix n n ℝ) {f g : k → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    energy (A.submatrix f g) ≤ energy A := by
  apply le_trans _ (sum_restrict hg (fun j => ∑ i, A i j^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun j _ => sum_restrict hf (fun i => A i (g j)^2) fun _ => sq_nonneg _

theorem energy_identity {k : Type} [Fintype k] {f : k → n} (hf : Function.Injective f)
    (g : k → n) : energy ((1 : Matrix n n ℝ).submatrix f g) ≤ Fintype.card k := by
  unfold energy
  apply le_trans (b := ∑ _ : k, (1:ℝ)) _ (by simp)
  apply sum_le_sum
  intro j _
  have h := sum_restrict hf (fun i => (1 : Matrix n n ℝ) i (g j) ^ 2) fun _ => sq_nonneg _
  simpa [Matrix.one_apply] using h

omit [DecidableEq n] in
theorem energy_sub (A B : Matrix m n ℝ) {s t : ℝ} (ht : 0 ≤ t)
    (ha : energy A ≤ s) (hb : energy B ≤ s * t^2) :
    energy (A-B) ≤ s * (1+t)^2 := by
  rcases ht.eq_or_lt with rfl | ht
  · have hz : energy B = 0 := le_antisymm (by simpa using hb)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    have h : B = 0 := by
      ext i j
      have col := (sum_eq_zero_iff_of_nonneg (s := univ)
        (fun j _ => sum_nonneg (s := univ) (fun i _ => sq_nonneg (B i j)))).mp hz j (mem_univ j)
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (B i j))).mp col i (mem_univ _))
    simpa [h] using ha.trans_eq (show s = s * (1+(0:ℝ))^2 by ring)
  have h : t * energy (A-B) ≤ (1+t)*(t*energy A + energy B) := by
    simp only [energy, mul_add, mul_sum, ← sum_add_distrib, Matrix.sub_apply]
    exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
      by nlinarith only [sq_nonneg (t * A i j + B i j)]
  apply le_of_mul_le_mul_left _ ht
  exact h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha ht.le) hb) (by positivity)).trans_eq (by ring))

#print axioms rank_loss
#print axioms log_det
end ATG.Dyadic
