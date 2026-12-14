import CompareMap
import ModExact
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A restriction over an arbitrary extension field expands into powers
of a fixed list of coefficients. A linear projection back to the base
field can be applied after the products are formed, without any degree
bound on the extension. -/
namespace ATG.Ordinary
open ATG.ModOrder Finset

variable {ι K L : Type} [Field K] [Field L] [Fintype ι] [DecidableEq ι]
    (e : K →+* L) {X Y : Raw ι K}

private theorem mapped_power (f : ∀ i, X.axis i → Y.axis i → L)
    (h : ∀ x : Key X.axis, e (X.entry x) =
      ∑ y : Key Y.axis, e (Y.entry y) * ∏ i, f i (x i) (y i))
    (n : ℕ) (x : Key (X.tensorPow n).axis) :
    e ((X.tensorPow n).entry x) = ∑ y : Key (Y.tensorPow n).axis,
      e ((Y.tensorPow n).entry y) * ∏ i, ∏ j : Fin n, f i (x i j) (y i j) := by
  change e (∏ j : Fin n, X.entry (fun i => x i j)) = _
  simp only [map_prod,h]
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (transposeKeys Y.axis n)
  intro y
  change e (∏ j : Fin n, Y.entry (fun i => y i j)) * _ = _
  rw [map_prod, prod_mul_distrib, prod_comm (s := univ (α := ι))]
  rfl

/-- The same projection and local coefficient functions work for every
power, including the empty product. -/
theorem project_powers (h : (Raw.map e X).Res (Raw.map e Y)) :
    ∃ (π : L → K) (f : ∀ i, X.axis i × Y.axis i → L),
      ∀ n (x : Key (X.tensorPow n).axis),
        (X.tensorPow n).entry x = ∑ y : Key (Y.tensorPow n).axis,
          (Y.tensorPow n).entry y * π (∏ i, ∏ j : Fin n, f i (x i j,y i j)) := by
  letI : Algebra K L := e.toAlgebra
  obtain ⟨π,hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr e.injective)
  have fix (a : K) : π (e a) = a := DFunLike.congr_fun hπ a
  have scale (a : K) (b : L) : π (e a * b) = a * π b := π.map_smul a b
  obtain ⟨f,hf⟩ := h
  refine ⟨π,fun i z => f i z.1 z.2,fun n x => ?_⟩
  rw [← fix ((X.tensorPow n).entry x), mapped_power (X := X) (Y := Y) e f hf, map_sum]
  exact sum_congr rfl fun y _ => scale _ _

#print axioms project_powers
end ATG.Ordinary
