import MatrixSpectrum
import SharedBlocks
import WireExample
import FluxTerminals

/-! Connecting the abstract optimum to matrices. Only nonzero matrices
enter the real-valued supremum. A zero error term needs no test. -/
noncomputable section
namespace ATG.MatrixSpectrum
open ATG.Modular Real Matrix
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

def optimum (δ : ℝ) (M : Matrix m n K) (_ : M ≠ 0) :=
  sSup (Set.range fun φ : Spectrum K => δ * (log (φ.value M) / log 2))

theorem optimum_eq (δ : ℝ) (M : Matrix m n K) (nz : M ≠ 0) :
    optimum δ M nz = logRank δ M.rank := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨rankPoint K,rfl⟩,?_⟩
  rintro _ ⟨φ,rfl⟩
  change δ * (log (φ.value M) / log 2) ≤ logRank δ M.rank
  rw [φ.unique]
  exact le_rfl

open ATG.Wire.Diagonal
attribute [local instance] unitMetric

theorem optimum_atlas (δ : ℝ) (M : Matrix m n K) (nz : M ≠ 0) :
    optimum δ M nz = δ * atlas.optimum M.rank := by
  obtain ⟨h,ok,eq,_⟩ := atlas.attained false gathering ⟨bits,flat⟩ M.rank
  rw [optimum_eq, ← eq, unique ok]
  rfl

theorem matrix_tests (M : Matrix m n K) (nz : M ≠ 0) (seed : Finset Bool) (b : ℝ) :
    atlas.Tested false seed M.rank b ↔ optimum 1 M nz ≤ b := by
  rw [optimum_atlas,one_mul,atlas.optimum_iff_tests false seed gathering ⟨bits,flat⟩]

#print axioms optimum_eq
#print axioms optimum_atlas
#print axioms matrix_tests
end ATG.MatrixSpectrum

namespace ATG.Radix.Shared
open ATG.MatrixSpectrum ATG.Modular ATG.Dyadic ATG.ErrorSpectrum Matrix Finset
open scoped Classical

variable {X Y R L U : Type} [Fintype X] [Fintype Y] [Fintype R] [Fintype L] [Fintype U]
    [Nonempty L] [Nonempty U] [Nonempty R] (row : R × L ↪ X) (col : R × U ↪ Y)

omit [Nonempty R] in
theorem target_rank : (target row col).rank = Fintype.card R := by
  let P : Matrix X R ℝ := Matrix.of fun x i => if ∃ a, row (i,a) = x then 1 else 0
  let Q : Matrix R Y ℝ := Matrix.of fun i y => if ∃ b, col (i,b) = y then 1 else 0
  have decomp : target row col = P * Q := by
    ext x y
    rw [Matrix.mul_apply,target,Matrix.of_apply]
    split
    · rename_i on
      obtain ⟨i,a,b,rfl,rfl⟩ := on
      rw [sum_eq_single i]
      · simp [P,Q,row.injective.eq_iff,col.injective.eq_iff]
      · intro j _ ne
        simp [P,row.injective.eq_iff,ne]
      · simp
    · rename_i off
      symm
      apply sum_eq_zero
      intro i _
      by_cases ra : ∃ a, row (i,a) = x
      · have ca : ¬ ∃ b, col (i,b) = y := by
          rintro ⟨b,hb⟩
          exact off ⟨i,ra.choose,b,ra.choose_spec,hb⟩
        simp [Q,ca]
      · simp [P,ra]
  apply le_antisymm
  · rw [decomp]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  · let w := blocks row col
    let j := (⟨0,w.positive⟩ : Fin (Fintype.card (L × U)))
    have le := subrank (target row col) (w.rows j) (w.cols j)
    rwa [w.identity j,rank_one,Fintype.card_fin] at le

theorem nonzero : target row col ≠ 0 := by
  intro h
  have r := target_rank row col
  rw [h,rank_zero] at r
  exact Fintype.card_pos.ne r

theorem price (δ : ℝ) : optimum δ (target row col) (nonzero row col) =
    logRank δ (Fintype.card R) := by rw [optimum_eq, target_rank]

theorem spectral_modular (D : ℕ) (hD : 2 ≤ D) (A H : Matrix X Y ℤ) {b q : ℕ}
    (hq : 0 < q) {ε δ : ℝ} (he : 0 ≤ ε) (ht : 0 < theta ε b q) (hd : 0 ≤ δ)
    (err : energy (target row col - Radix.perturbed D A H b q) ≤ ε^2 * energy (target row col)) :
    ∃ nz : Radix.scaled D A b ≠ 0,
      theta ε b q * (optimum δ (target row col) (nonzero row col) -
        optimum δ (Radix.scaled D A b) nz) ≤ δ * entropy (theta ε b q) (alpha ε) (beta b q) := by
  have h := (retained he hq ht (Fintype.card R)).trans
    (Radix.robust_cut_rank D hD _ (blocks row col) A H b q hq ε he (Radix.small_error he ht) err)
  have nz : Radix.scaled D A b ≠ 0 := by
    intro z
    rw [z,rank_zero,Nat.cast_zero] at h
    exact not_lt_of_ge h (mul_pos ht (Nat.cast_pos.mpr Fintype.card_pos))
  refine ⟨nz,?_⟩
  rw [price, optimum_eq]
  exact modular row col D hD A H hq he ht hd err

#print axioms target_rank
#print axioms price
#print axioms spectral_modular

theorem spectral_ordinary (Z : Matrix X Y ℝ) {ε δ : ℝ} (he : 0 ≤ ε)
    (ht : 0 < 1-alpha ε) (hd : 0 ≤ δ)
    (err : energy (target row col - Z) ≤ ε^2 * energy (target row col)) :
    ∃ nz : Z ≠ 0, (1-alpha ε) * (optimum δ (target row col) (nonzero row col) -
      optimum δ Z nz) ≤ δ * entropy (1-alpha ε) (alpha ε) 0 := by
  have lt := Radix.small_error he (show 0 < theta ε 0 1 by simpa [theta,beta] using ht)
  have nz : Z ≠ 0 := by
    intro hz
    rw [hz,sub_zero,mass] at err
    have hp : (0:ℝ) < Fintype.card (L × U) * (Fintype.card R : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    exact not_lt_of_ge err (mul_lt_of_lt_one_left hp (by nlinarith))
  refine ⟨nz,?_⟩
  rw [price, optimum_eq]
  exact ordinary row col Z he ht hd err

#print axioms spectral_ordinary
end ATG.Radix.Shared

namespace ATG.Flux.Code
open ATG.MatrixSpectrum ATG.Modular Real Filter Asymptotics
variable (W : ℕ → Code) {N : ℕ → ℕ} {δ : ℝ} {M : ℕ → ℝ}

/-- Two-terminal version of a spectral upper bound. -/
def Uniform (C : Code) (δ : ℝ) (Z : Matrix C.X C.Y ℝ) (c : ℝ) :=
  ∀ φ : Spectrum ℝ, δ * (log (φ.value Z) / log 2) ≤ c

theorem uniform_ordinary (hd : 0 ≤ δ) (Z : ∀ i, Matrix (W i).X (W i).Y ℝ)
    (grow : Tendsto N atTop atTop)
    (sizeBound : (fun i => log ((W i).size : ℝ)) =O[atTop] (fun i => (N i:ℝ)))
    (error : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x y,
      |((W i).M x y : ℝ) - Z i x y| ≤ exp (-c * N i))
    (price : ∀ i, (W i).Uniform δ (Z i) (M i)) :
    ∀ᶠ i in atTop, (W i).flux δ ≤ M i := by
  filter_upwards [ordinary_flux W hd Z grow sizeBound error] with i h
  exact h.trans (price i (rankPoint ℝ))

theorem uniform_grid (hd : 0 ≤ δ) {base : ℕ} (hb : 2 ≤ base) {b q : ℕ → ℕ}
    (A H : ∀ i, Matrix (W i).X (W i).Y ℤ)
    (grow : Tendsto N atTop atTop)
    (sizeBound : (fun i => log ((W i).size : ℝ)) =O[atTop] (fun i => (N i:ℝ)))
    (hq : ∀ᶠ i in atTop, 1 ≤ q i)
    (den : (fun i => log (2+(b i:ℝ))) =o[atTop] (fun i => (N i:ℝ)))
    (error : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x y,
      |((W i).M x y : ℝ) - Radix.perturbed base (A i) (H i) (b i) (q i) x y| ≤ exp (-c * N i))
    (price : ∀ i, (W i).Uniform δ (Radix.scaled base (A i) (b i)) (M i)) :
    (fun i => max 0 ((W i).flux δ - M i)) =o[atTop] (fun i => (N i:ℝ)) := by
  have h := grid_flux W hd hb A H grow sizeBound hq den error
  rw [isLittleO_iff] at h ⊢
  intro ε he
  filter_upwards [h he] with i hi
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)] at hi ⊢
  exact (max_le_max le_rfl (sub_le_sub_left (price i (rankPoint ℝ)) _)).trans hi

#print axioms uniform_ordinary
#print axioms uniform_grid
end ATG.Flux.Code
