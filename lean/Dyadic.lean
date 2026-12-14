import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Divisibility of minors after clearing dyadic denominators. -/
noncomputable section
namespace ATG.Dyadic
open Matrix Finset Module
variable {m n k l : Type} [Fintype m] [Fintype n] [Fintype l]

theorem subrank (A : Matrix m n ℝ) (f : k → m) (g : l → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  classical
  have step (B : Matrix m n ℝ) : (B.submatrix f id).rank ≤ B.rank := by
    have h := submatrix_mul (1 : Matrix m m ℝ) B f id id Function.bijective_id
    rw [Matrix.one_mul, submatrix_id_id] at h
    rw [h]
    exact rank_mul_le_right _ _
  have h := submatrix_mul (A.submatrix f id) (1 : Matrix n n ℝ) id id g Function.bijective_id
  rw [Matrix.mul_one, submatrix_id_id, submatrix_submatrix] at h
  change A.submatrix f g = _ at h
  rw [h]
  exact (rank_mul_le_left _ _).trans (step A)

private theorem pick (A : Matrix m n ℝ) (s : ℕ) (hs : A.rank = s) :
    ∃ f : Fin s → m, Function.Injective f ∧ LinearIndependent ℝ (A.row ∘ f) := by
  rw [rank_eq_finrank_span_row] at hs
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.row)
  rw [hs] at h
  obtain ⟨v, hv, _, ind⟩ := h
  choose f hf using hv
  have eq : A.row ∘ f = v := funext hf
  rw [← eq] at ind
  exact ⟨f, Function.Injective.of_comp ind.injective, ind⟩

theorem minor (A : Matrix m n ℝ) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n),
      Function.Injective f ∧ Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f,hf,h⟩ := pick A _ rfl
  let B := A.submatrix f id
  have r : Bᵀ.rank = A.rank := by
    rw [rank_transpose, LinearIndependent.rank_matrix (show LinearIndependent ℝ B.row from h),
      Fintype.card_fin]
  obtain ⟨g,hg,t⟩ := pick Bᵀ _ r
  refine ⟨f,g,hf,hg, ?_⟩
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp t))

abbrev realM (A : Matrix m n ℤ) := A.map (fun v => (v : ℝ))

variable [DecidableEq n]

private theorem mixed_size (A H : Matrix n n ℤ) (S : Finset n)
    (hn : (Matrix.of (S.piecewise A H)).det ≠ 0) :
    S.card ≤ (realM A).rank := by
  classical
  have nz : (realM (Matrix.of (S.piecewise A H))).det ≠ 0 := by
    rw [realM, ← Int.cast_det]
    exact_mod_cast hn
  have ind := (linearIndependent_rows_of_det_ne_zero nz).comp
    (fun i : ↥S => i.val) Subtype.val_injective
  have eq : (realM (Matrix.of (S.piecewise A H))).row ∘ (fun i : ↥S => i.val) =
      (realM A).row ∘ (fun i : ↥S => i.val) := by
    funext i j
    simp [realM, Matrix.row, Finset.piecewise, i.property]
  rw [eq] at ind
  rw [rank_eq_finrank_span_row, ← Fintype.card_coe]
  apply le_trans (linearIndependent_iff_card_eq_finrank_span.mp ind).le
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- A rank R integer matrix plus an entrywise multiple of M has every
order-s minor divisible by M^(s-R), with truncated natural subtraction. -/
theorem divisible (A H : Matrix n n ℤ) (M : ℤ) :
    M ^ (Fintype.card n - (realM A).rank) ∣ (A + M • H).det := by
  classical
  let f := (detRowAlternating (n := n) (R := ℤ)).toMultilinearMap
  change _ ∣ f (A + M • H)
  rw [f.map_add_univ]
  apply Finset.dvd_sum
  intro S _
  let B := Matrix.of (S.piecewise A H)
  let v := fun i => if i ∈ Sᶜ then M else 1
  have e : Matrix.of (S.piecewise A (M • H)) = Matrix.of (fun i j => v i * B i j) := by
    ext i j
    by_cases h : i ∈ S <;> simp [B, v, Finset.piecewise, h, -zsmul_eq_mul]
  change _ ∣ (Matrix.of (S.piecewise A (M • H))).det
  rw [e, det_mul_column]
  have pv : ∏ i, v i = M ^ (Fintype.card n - S.card) := by
    unfold v
    rw [prod_ite_mem _ _ (fun _ => M), univ_inter, prod_const, card_compl]
  rw [pv]
  by_cases h : B.det = 0
  · simp [h]
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le_sub_left (mixed_size A H S h) _)) _

#print axioms minor
#print axioms divisible

/-- A = 2^b Z and G = 2^q H. -/
def scaled (A : Matrix m n ℤ) (b : ℕ) : Matrix m n ℝ :=
  ((2:ℝ)^b)⁻¹ • realM A

def perturbed (A H : Matrix m n ℤ) (b q : ℕ) : Matrix m n ℝ :=
  scaled (A + (2:ℤ)^(b+q) • H) b

omit [DecidableEq n] in
theorem rank_scaled (A : Matrix m n ℤ) (b : ℕ) :
    (scaled A b).rank = (realM A).rank := by
  classical
  have aux (B : Matrix m n ℝ) (t : ℝ) : (t • B).rank ≤ B.rank := by
    simpa using rank_mul_le_right (t • (1 : Matrix m m ℝ)) B
  apply le_antisymm (aux _ _)
  have h := aux (scaled A b) (2^b)
  simpa [scaled, smul_smul] using h

theorem det_lower (A H : Matrix n n ℤ) (b q : ℕ) (hn : (perturbed A H b q).det ≠ 0) :
    ((Fintype.card n : ℝ)*q - (realM A).rank*(b+(q:ℝ))) * Real.log 2 ≤
      Real.log |(perturbed A H b q).det| := by
  let D := A + (2 : ℤ)^(b+q) • H
  have eq : (perturbed A H b q).det =
      ((2:ℝ)^b)⁻¹ ^ Fintype.card n * (D.det : ℝ) := by
    rw [perturbed, scaled, det_smul, Int.cast_det]
  rw [eq] at hn ⊢
  have nz : (D.det : ℝ) ≠ 0 := right_ne_zero_of_mul hn
  have nz' : D.det ≠ 0 := by exact_mod_cast nz
  have low : ((2 : ℝ)^(b+q))^(Fintype.card n - (realM A).rank) ≤ |(D.det : ℝ)| := by
    have lowInt : ((2:ℤ)^(b+q))^(Fintype.card n - (realM A).rank) ≤ |D.det| := by
      by_contra! h
      exact nz' (Int.eq_zero_of_abs_lt_dvd (divisible A H _) h)
    exact_mod_cast lowInt
  have l := Real.log_le_log (by positivity) low
  have sm := rank_le_card_width (realM A)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub sm, Nat.cast_add, Real.log_abs] at l
  rw [Real.log_abs, Real.log_mul (by positivity) nz, Real.log_pow, Real.log_inv, Real.log_pow]
  linarith

#print axioms det_lower
end ATG.Dyadic
