import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Spectral points for two terminals over an arbitrary field.
Local restrictions are multiplication on the two sides of the matrix.
Rectangular matrices and the zero-dimensional case are included. -/
noncomputable section
namespace ATG.MatrixSpectrum
open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {m n p q u v : Type}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype u] [Fintype v]

def Restricts (M : Matrix m n K) (N : Matrix p q K) : Prop :=
  ∃ (L : Matrix p m K) (R : Matrix n q K), L * M * R = N

omit [Fintype u] [Fintype v] in
theorem Restricts.trans {M : Matrix m n K} {N : Matrix p q K} {Z : Matrix u v K}
    (h : Restricts M N) (g : Restricts N Z) : Restricts M Z := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨C,D,rfl⟩ := g
  exact ⟨C*A,B*D,by simp only [Matrix.mul_assoc]⟩

omit [Fintype p] in
theorem Restricts.monotone {M : Matrix m n K} {N : Matrix p q K}
    (h : Restricts M N) : N.rank ≤ M.rank := by
  obtain ⟨L,R,rfl⟩ := h
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Factoring through the range gives both restrictions. -/
theorem normal (M : Matrix m n K) :
    Restricts M (1 : Matrix (Fin M.rank) (Fin M.rank) K) ∧
    Restricts (1 : Matrix (Fin M.rank) (Fin M.rank) K) M := by
  classical
  let f := M.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) := (Module.finBasis K _).equivFun
  let L := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let R := e.toLinearMap.comp f.rangeRestrict
  have factor : L.comp R = Matrix.toLin' M := by
    rw [Matrix.toLin'_apply']
    apply LinearMap.ext
    intro x
    change ((e.symm (e (f.rangeRestrict x))) : m → K) = f x
    rw [e.symm_apply_apply]
    rfl
  have inj : Function.Injective L := Subtype.val_injective.comp e.symm.injective
  have sur : Function.Surjective R :=
    e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨P,hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨Q,hQ⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have eq : LinearMap.toMatrix' L * LinearMap.toMatrix' R = M := by
    rw [← LinearMap.toMatrix'_comp,factor,LinearMap.toMatrix'_toLin']
  refine ⟨⟨LinearMap.toMatrix' P,LinearMap.toMatrix' Q,?_⟩,
    ⟨LinearMap.toMatrix' L,LinearMap.toMatrix' R,by rw [Matrix.mul_one,eq]⟩⟩
  calc
    _ = (LinearMap.toMatrix' P * LinearMap.toMatrix' L) *
        (LinearMap.toMatrix' R * LinearMap.toMatrix' Q) := by
      conv => lhs; lhs; rhs; rw [← eq]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hP,hQ,
      LinearMap.toMatrix'_id, Matrix.one_mul]

private theorem truncate {i j : ℕ} (le : i ≤ j) :
    Restricts (1 : Matrix (Fin j) (Fin j) K) (1 : Matrix (Fin i) (Fin i) K) := by
  let D := (1 : Matrix (Fin j) (Fin j) K)
  let f := Fin.castLE le
  refine ⟨D.submatrix f id,D.submatrix id f,?_⟩
  rw [Matrix.mul_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
  simp only [D,Matrix.one_mul,submatrix_one f (Fin.castLE_injective le)]

theorem restrict_iff (M : Matrix m n K) (N : Matrix p q K) :
    Restricts M N ↔ N.rank ≤ M.rank :=
  ⟨Restricts.monotone,fun h => (normal M).1.trans ((truncate h).trans (normal N).2)⟩

#print axioms normal
#print axioms restrict_iff

theorem Restricts.tensor {M : Matrix m n K} {N : Matrix p q K}
    {u v s t : Type} {M' : Matrix u v K} {N' : Matrix s t K}
    (h : Restricts M M') (g : Restricts N N') :
    Restricts (M ⊗ₖ N) (M' ⊗ₖ N') := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨C,D,rfl⟩ := g
  exact ⟨A ⊗ₖ C,B ⊗ₖ D,by rw [mul_kronecker_mul,mul_kronecker_mul]⟩

theorem Restricts.direct {M : Matrix m n K} {N : Matrix p q K}
    {u v s t : Type} {M' : Matrix u v K} {N' : Matrix s t K}
    (h : Restricts M M') (g : Restricts N N') :
    Restricts (fromBlocks M 0 0 N) (fromBlocks M' 0 0 N') := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨C,D,rfl⟩ := g
  exact ⟨fromBlocks A 0 0 C,fromBlocks B 0 0 D,by simp [fromBlocks_multiply]⟩

theorem rank_tensor (M : Matrix m n K) (N : Matrix p q K) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  have eq := le_antisymm ((normal M).2.tensor (normal N).2).monotone
    ((normal M).1.tensor (normal N).1).monotone
  rwa [one_kronecker_one,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at eq

theorem rank_direct (M : Matrix m n K) (N : Matrix p q K) :
    (fromBlocks M 0 0 N).rank = M.rank + N.rank := by
  have eq := le_antisymm ((normal M).2.direct (normal N).2).monotone
    ((normal M).1.direct (normal N).1).monotone
  rwa [fromBlocks_one,rank_one,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at eq

omit [Fintype p] in
theorem rank_local (M : Matrix m n K) (A : Matrix p m K) (B : Matrix n q K) :
    (A * M * B).rank ≤ M.rank :=
  Restricts.monotone ⟨A,B,rfl⟩

#print axioms rank_local
#print axioms rank_tensor
#print axioms rank_direct

/-- The spectral axioms on all finite matrices over the fixed field. -/
structure Spectrum (K : Type) [Field K] where
  value : {m n : Type} → [Fintype m] → [Fintype n] → Matrix m n K → ℝ
  nonnegative : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n K), 0 ≤ value M
  zero : ∀ {m n : Type} [Fintype m] [Fintype n], value (0 : Matrix m n K) = 0
  unit : value (1 : Matrix (Fin 1) (Fin 1) K) = 1
  mono : ∀ {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {M : Matrix m n K} {N : Matrix p q K}, Restricts M N → value N ≤ value M
  direct : ∀ {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix m n K) (N : Matrix p q K), value (fromBlocks M 0 0 N) = value M + value N
  tensor : ∀ {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix m n K) (N : Matrix p q K), value (M ⊗ₖ N) = value M * value N

def rankPoint (K : Type) [Field K] : Spectrum K where
  value M := M.rank
  nonnegative M := Nat.cast_nonneg _
  zero := by simp [rank_zero]
  unit := by simp [rank_one]
  mono h := Nat.cast_le.mpr h.monotone
  direct M N := by rw [rank_direct,Nat.cast_add]
  tensor M N := by rw [rank_tensor,Nat.cast_mul]

namespace Spectrum
variable (Φ : Spectrum K)

theorem same_rank (M : Matrix m n K) (N : Matrix p q K) (eq : M.rank = N.rank) :
    Φ.value M = Φ.value N :=
  le_antisymm (Φ.mono ((restrict_iff N M).mpr eq.le))
    (Φ.mono ((restrict_iff M N).mpr eq.ge))

theorem identity (r : ℕ) : Φ.value (1 : Matrix (Fin r) (Fin r) K) = r := by
  induction r with
  | zero =>
    rw [Φ.same_rank _ (0 : Matrix (Fin 1) (Fin 1) K) (by simp [rank_one,rank_zero]), Φ.zero]
    simp
  | succ r ih =>
    let I := (1 : Matrix (Fin r) (Fin r) K)
    let J := (1 : Matrix (Fin 1) (Fin 1) K)
    rw [Φ.same_rank _ (fromBlocks I 0 0 J) (by rw [rank_direct]; simp [I,J,rank_one]),
      Φ.direct, show Φ.value I = r from ih, show Φ.value J = 1 from Φ.unit, Nat.cast_succ]

theorem unique (M : Matrix m n K) : Φ.value M = (M.rank : ℝ) := by
  rw [Φ.same_rank M (1 : Matrix (Fin M.rank) (Fin M.rank) K)
    (by rw [rank_one,Fintype.card_fin]), identity]

theorem positive (M : Matrix m n K) (nz : M ≠ 0) : 0 < Φ.value M := by
  rw [unique]
  apply Nat.cast_pos.mpr
  by_contra! bad
  obtain ⟨A,B,rfl⟩ := (restrict_iff (0 : Matrix (Fin 1) (Fin 1) K) M).mpr
    (by rw [rank_zero]; exact bad)
  simp at nz

#print axioms rankPoint
#print axioms unique
#print axioms positive
end Spectrum
end ATG.MatrixSpectrum
