import SliceLocal
import SignSlice
import RankBridge

/-! Projection from many legs to two terminals. All intermediate
words of the ideal support are determined by the first terminal. -/
noncomputable section
namespace ATG.Slice
open ATG.Signed ATG.Dyadic ATG.Modular ATG.ErrorSpectrum ATG.MatrixSpectrum
open ATG.Radix.Shared Matrix Finset
variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
  {D : ι → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (w : X → Word D)

def lift (T : Matrix X Y ℝ) : Matrix (X × Y) (Word D) ℝ :=
  Matrix.of fun p v => if v = w p.1 then T p.1 p.2 else 0


theorem lift_energy (T : Matrix X Y ℝ) : energy (lift w T) = energy T := by
  unfold energy
  rw [sum_comm, Fintype.sum_prod_type]
  simp only [lift, Matrix.of_apply, ite_pow, zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq',mem_univ,if_true]
  exact sum_comm

def reduceInt (s : Draw D) (A : Matrix (X × Y) (Word D) ℤ) : Matrix X Y ℤ :=
  Matrix.of fun x y => char s (w x) * ∑ v, char s v * A (x,y) v

omit [Fintype X] [Fintype Y] in
theorem exact (s : Draw D) (T : Matrix X Y ℝ) : reduce w s (lift w T) = T := by
  ext x y
  have hh : (char s (w x) : ℝ)^2 = 1 := by exact_mod_cast char_sq s (w x)
  simp only [reduce,lift,Matrix.of_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  rw [← mul_assoc, ← sq, hh, one_mul]

omit [Fintype X] [Fintype Y] in
theorem difference (s : Draw D) (T : Matrix X Y ℝ) (Z : Matrix (X × Y) (Word D) ℝ) :
    reduce w s (lift w T - Z) = T - reduce w s Z := by
  have lin (A : Matrix (X × Y) (Word D) ℝ) :
      reduce w s (A-Z) = reduce w s A - reduce w s Z := by
    ext x y
    simp only [reduce, Matrix.of_apply, Matrix.sub_apply,mul_sub,sum_sub_distrib]
  rw [lin,exact]

omit [Fintype X] [Fintype Y] [∀ j, DecidableEq (D j)] in
theorem scaled (s : Draw D) (A : Matrix (X × Y) (Word D) ℤ) (u b : ℕ) :
    reduce w s (Radix.scaled u A b) = Radix.scaled u (reduceInt w s A) b := by
  ext x y
  simp only [reduce,reduceInt,Radix.scaled,realM,Matrix.of_apply,Matrix.map_apply,
    Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_sum]
  rw [mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype Y] [∀ j, DecidableEq (D j)] in
theorem perturbed (s : Draw D) (A H : Matrix (X × Y) (Word D) ℤ) (u b q : ℕ) :
    reduce w s (Radix.perturbed u A H b q) =
      Radix.perturbed u (reduceInt w s A) (reduceInt w s H) b q := by
  have lin (Z : Matrix (X × Y) (Word D) ℝ) (c : ℝ) :
      reduce w s (Z + c • realM H) = reduce w s Z + c • realM (reduceInt w s H) := by
    ext x y
    simp only [reduce,reduceInt,realM,Matrix.of_apply,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_sum,mul_add,sum_add_distrib]
    congr 1
    rw [mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [Radix.perturbed,lin,scaled,Radix.perturbed]

#print axioms exact
#print axioms perturbed

variable {R L U : Type} [Fintype R] [Fintype L] [Fintype U]
    [Nonempty R] [Nonempty L] [Nonempty U] (row : R × L ↪ X) (col : R × U ↪ Y)

/-- A common choice of signs works for the entire error. The extracted
two-terminal matrix has an actual spectral optimum, with no box hypothesis. -/
theorem many_legs {u b q : ℕ} (hu : 2 ≤ u) (hq : 0 < q) {ε δ : ℝ} (he : 0 ≤ ε)
    (ht : 0 < theta ε b q) (hd : 0 ≤ δ) (A H : Matrix (X × Y) (Word D) ℤ)
    (err : energy (lift w (target row col) - Radix.perturbed u A H b q) ≤
      ε^2 * energy (lift w (target row col))) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input (Radix.scaled u A b))
        (output ι (reduce w s (Radix.scaled u A b))) ∧
      ∃ nz : reduce w s (Radix.scaled u A b) ≠ 0,
      theta ε b q * (logRank δ (Fintype.card R) -
        optimum δ (reduce w s (Radix.scaled u A b)) nz) ≤
        δ * entropy (theta ε b q) (alpha ε) (beta b q) := by
  obtain ⟨s,le⟩ := good w (lift w (target row col) - Radix.perturbed u A H b q)
  have small := le.trans err
  rw [difference,perturbed,lift_energy] at small
  obtain ⟨nz,h⟩ := spectral_modular row col u hu (reduceInt w s A) (reduceInt w s H) hq he ht hd small
  rw [price] at h
  refine ⟨s,reduce_restriction w s _,?_⟩
  rw [scaled]
  exact ⟨nz,h⟩

theorem many_legs_ordinary {ε δ : ℝ} (he : 0 ≤ ε) (ht : 0 < 1-alpha ε)
    (hd : 0 ≤ δ) (Z : Matrix (X × Y) (Word D) ℝ)
    (err : energy (lift w (target row col) - Z) ≤ ε^2 * energy (lift w (target row col))) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input Z) (output ι (reduce w s Z)) ∧
      ∃ nz : reduce w s Z ≠ 0,
      (1-alpha ε) * (logRank δ (Fintype.card R) - optimum δ (reduce w s Z) nz) ≤
        δ * entropy (1-alpha ε) (alpha ε) 0 := by
  obtain ⟨s,le⟩ := good w (lift w (target row col) - Z)
  have small := le.trans err
  rw [difference,lift_energy] at small
  obtain ⟨nz,h⟩ := spectral_ordinary row col (reduce w s Z) he ht hd small
  rw [price] at h
  exact ⟨s,reduce_restriction w s _,nz,h⟩

#print axioms many_legs
#print axioms many_legs_ordinary
end ATG.Slice
