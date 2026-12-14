import LiftSharedSpectrum
import MatrixSpectrum

/-! Flattening after taking tensor powers. The row and column
permutations separate the first tensor factor from the rest, including
the zeroth power and the case of an empty coordinate alphabet. -/
noncomputable section
namespace ATG.Lift.Shared
open ATG.ModOrder ATG.Precision Matrix
open scoped Kronecker

variable {ι K : Type} [DecidableEq ι] {A : ι → Type}

private def columnsSucc (i₀ : ι) (A : ι → Type) (n : ℕ) :
    Columns i₀ A × Columns i₀ (Axis A n) ≃ Columns i₀ (Axis A (n+1)) where
  toFun p i := Fin.cons (α := fun _ => A i.val) (p.1 i) (p.2 i)
  invFun z := (fun i => z i 0,fun i j => z i j.succ)
  left_inv p := by ext <;> simp
  right_inv z := by
    funext i
    exact Fin.cons_self_tail (z i)

private theorem split_key (i₀ : ι) (n : ℕ)
    (u : A i₀ × Axis A n i₀) (v : Columns i₀ A × Columns i₀ (Axis A n)) (i : ι) :
    combine (A := Axis A (n+1)) i₀ (Fin.cons (α := fun _ => A i₀) u.1 u.2)
        (columnsSucc i₀ A n v) i =
      Fin.cons (α := fun _ => A i) (combine i₀ u.1 v.1 i) (combine i₀ u.2 v.2 i) := by
  by_cases h : i = i₀
  · subst i
    simp [combine]
  · simp [combine,h,columnsSucc]

/-- This coordinate expression is also available over fields with no norm. -/
def tensorPow [Field K] (U : Data K A) (n : ℕ) : Data K (Axis A n) :=
  fun x => ∏ j, U (fun i => x i j)

private theorem flatten_step [Field K] (i₀ : ι) (U : Data K A) (n : ℕ) :
    (matrix i₀ (tensorPow U (n+1))).submatrix
      (Fin.consEquiv (fun _ : Fin (n+1) => A i₀)) (columnsSucc i₀ A n) =
      matrix i₀ U ⊗ₖ matrix i₀ (tensorPow U n) := by
  ext ⟨u,w⟩ ⟨v,z⟩
  rw [Matrix.kronecker_apply]
  change (∏ j : Fin (n+1), U (fun i => combine (A := Axis A (n+1)) i₀
    (Fin.cons (α := fun _ => A i₀) u w) (columnsSucc i₀ A n (v,z)) i j)) = _
  simp only [split_key i₀ n (u,w) (v,z), Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

variable [Fintype ι] [∀ i, Fintype (A i)]

theorem matrix_power_field [Field K] (i₀ : ι) (U : Data K A) (n : ℕ) :
    (matrix i₀ (tensorPow U n)).rank = (matrix i₀ U).rank ^ n := by
  induction n with
  | zero =>
    let rows := Equiv.ofUnique (Fin 1) (Axis A 0 i₀)
    let cols := Equiv.ofUnique (Fin 1) (Columns i₀ (Axis A 0))
    have one : (matrix i₀ (tensorPow U 0)).submatrix rows cols = 1 := by
      ext i j
      simp [matrix,tensorPow,Matrix.one_apply,Subsingleton.elim i j]
    rw [← Matrix.rank_submatrix _ rows cols,one,rank_one,Fintype.card_fin,pow_zero]
  | succ n ih =>
    rw [← Matrix.rank_submatrix _ (Fin.consEquiv (fun _ : Fin (n+1) => A i₀))
      (columnsSucc i₀ A n),flatten_step,MatrixSpectrum.rank_tensor,ih,pow_succ']

theorem matrix_power [NormedField K] (i₀ : ι) (U : Data K A) (n : ℕ) :
    (matrix i₀ (powK U n)).rank = (matrix i₀ U).rank ^ n :=
  matrix_power_field i₀ U n

#print axioms matrix_power_field
#print axioms matrix_power
end ATG.Lift.Shared
