import ModularRank
import MatrixSpectrum

/-! The cut flattening of a tensor product reorders into the product
of its cut matrices. Multiply matrix restrictions in all coordinates
at once, so empty families and empty axes are included. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.MatrixSpectrum Matrix Finset

section Matrices
variable {J : Type} [Fintype J] {A B C D : J → Type}

private def piKronecker (M : ∀ j, Matrix (A j) (B j) ℚ) :
    Matrix (∀ j, A j) (∀ j, B j) ℚ :=
  Matrix.of fun x y => ∏ j, M j (x j) (y j)

variable [DecidableEq J] [∀ j, Fintype (B j)]

private theorem piKronecker_mul (L : ∀ j, Matrix (A j) (B j) ℚ)
    (M : ∀ j, Matrix (B j) (C j) ℚ) :
    piKronecker L * piKronecker M = piKronecker (fun j => L j * M j) := by
  ext x y
  simp only [piKronecker, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

variable [∀ j, Fintype (A j)]

private theorem piKronecker_restrict {M : ∀ j, Matrix (A j) (B j) ℚ}
    {N : ∀ j, Matrix (C j) (D j) ℚ} (h : ∀ j, Restricts (M j) (N j)) :
    Restricts (piKronecker M) (piKronecker N) := by
  choose L R eq using h
  refine ⟨piKronecker L, piKronecker R, ?_⟩
  rw [piKronecker_mul, piKronecker_mul]
  exact congrArg piKronecker (funext eq)

theorem rank_pi_matrix (M : ∀ j, Matrix (A j) (B j) ℚ) :
    (Matrix.of fun (x : ∀ j, A j) (y : ∀ j, B j) => ∏ j, M j (x j) (y j)).rank =
      ∏ j, (M j).rank := by
  let D (j : J) := (1 : Matrix (Fin (M j).rank) (Fin (M j).rank) ℚ)
  have one : piKronecker D = 1 := by
    ext x y
    simp only [piKronecker, D, Matrix.of_apply, Matrix.one_apply, prod_boole,
      mem_univ, forall_const, funext_iff]
  have eq := le_antisymm
    (piKronecker_restrict (M := D) (N := M) (fun j => (normal (M j)).2)).monotone
    (piKronecker_restrict (M := M) (N := D) (fun j => (normal (M j)).1)).monotone
  rw [one, Matrix.rank_one, Fintype.card_pi] at eq
  simpa only [Fintype.card_fin] using eq
end Matrices

theorem cutRank_product {ι : Type} [Fintype ι] [DecidableEq ι] (L : Finset ι)
    {J : Type} [Fintype J] (X : J → Based ι) :
    cutRank L (pointProd X) = ∏ j, cutRank L (X j) := by
  classical
  let e : (∀ j, Key (X j).axis) ≃ Key (pointProd X).axis :=
    { toFun := fun x i j => x j i
      invFun := fun z j i => z i j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M (j : J) := Matrix.of fun x y : Key (X j).axis => (X j).entries (mix L x y)
  unfold cutRank
  rw [← Matrix.rank_submatrix _ e e]
  refine Eq.trans ?_ (rank_pi_matrix M)
  congr 1
  ext x y
  refine Finset.prod_congr rfl fun j _ => ?_
  apply congrArg (X j).entries
  funext i
  by_cases h : i ∈ L <;> simp [e, mix, h]

#print axioms rank_pi_matrix
#print axioms cutRank_product
end ATG.Geo
