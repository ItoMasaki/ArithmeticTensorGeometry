import Bounds

/-!
A shared bit fixes the normalization of every positive label size.
For a fixed support we compare powers of its label to powers of its bit.
The comparison uses explicit truncations at active sites, including when
the other sites have one-dimensional factors.
-/

noncomputable section
namespace ATG

open LocalMaps

variable {n : ℕ} {K : Type} [Field K] {F : Type}

private theorem diagonal_coeff (d : Label n) (j : Key (fun i => Fin (d.dim i))) :
    coeff (d.entries (K := K)) j = ∑ k : Fin d.size, if j = d.key k then (1 : K) else 0 := by
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  unfold Label.entries coeff
  induction List.finRange d.size with
  | nil => rfl
  | cons k ks ih => simp only [List.map, sumOver, List.sum_cons, ih]

/-- Select the first coordinates at each active site and the identity elsewhere. -/
theorem diagonal_truncation (a b : Label n) (sites : a.support = b.support)
    (h : b.size ≤ a.size) : Sends (a.tensor (K := K)) b.tensor := by
  have dim_le (i : Fin n) : b.dim i ≤ a.dim i := by
    simp only [Label.dim, sites]
    split <;> simp [h]
  let sel := fun i => Fin.castLE (dim_le i)
  have laws : Laws K := ⟨one_mul, mul_one, zero_mul, mul_zero⟩
  apply selection_restriction laws _ List.mem_finRange sel a.entries
  intro j
  change _ = coeff (b.entries (K := K)) j
  rw [diagonal_coeff, diagonal_coeff]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    apply if_neg
    intro eq
    obtain ⟨i, hi⟩ := b.nonempty
    have at_i : (j i).val = k.val := by
      have e := congrArg Fin.val (congrFun eq i)
      simpa [pull, sel, Label.key, sites, hi] using e
    have small : k.val < b.size := by
      rw [← at_i]
      simpa [Label.dim, hi] using (j i).isLt
    exact hk ⟨⟨k.val, small⟩, rfl⟩
  · intro k
    have key : a.key (Fin.castLE h k) = pull sel (b.key k) := by
      funext i
      apply Fin.ext
      by_cases hi : i ∈ b.support <;> simp [Label.key, sites, hi, pull, sel]
    have inj : Function.Injective (pull sel) := by
      intro x y eq
      funext i
      exact Fin.castLE_injective (dim_le i) (congrFun eq i)
    simp only [key, inj.eq_iff]

/-- A power of a shared label stays on its original support. -/
def Label.power (d : Label n) (k : ℕ) : Label n :=
  ⟨d.support, d.size ^ k, d.nonempty, pow_pos d.positive k⟩

/-- On diagonal tensors we only require calibration at size two and additivity
on powers of any one label. No formula for other sizes is assumed. -/
structure BitFamily (n : ℕ) (K : Type) [Field K] (F : Type) where
  Δ : Finset (Fin n) → ℝ
  H : F → Placed n K → ℝ
  mono : ∀ f X Y, Sends X Y → H f Y ≤ H f X
  bit : ∀ f (d : Label n), d.size = 2 → H f d.tensor = Δ d.support
  powers : ∀ f (d : Label n) (k : ℕ), H f (d.power k).tensor = k * H f d.tensor

namespace BitFamily

variable (P : BitFamily n K F)

theorem compare (f : F) (a b : Label n) (sites : a.support = b.support)
    (k m : ℕ) (sizes : a.size ^ k ≤ b.size ^ m) :
    k * P.H f a.tensor ≤ m * P.H f b.tensor := by
  rw [← P.powers, ← P.powers]
  exact P.mono f _ _ (diagonal_truncation (b.power m) (a.power k) sites.symm sizes)

private theorem pow_le {a b k m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : k * Real.log a ≤ m * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.log_pow, ← Real.log_pow] at h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h

private theorem remove_slack (x y c : ℝ)
    (h : ∀ k : ℕ, k * x ≤ k * y + c) : x ≤ y := by
  by_contra! hxy
  obtain ⟨k, hk⟩ := exists_nat_gt (c / (x - y))
  have strict := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hk
  linarith [h k]

/-- Sandwich k copies between m bits and m+1 bits, where m is the floor
of k log₂ q. The additive slack of one bit disappears as k grows. -/
theorem diagonal (f : F) (d : Label n) : P.H f d.tensor = d.price P.Δ := by
  let b : Label n := ⟨d.support, 2, d.nonempty, by decide⟩
  have bitPrice : P.H f b.tensor = P.Δ d.support := P.bit f b rfl
  have nonneg : 0 ≤ P.Δ d.support := by
    have h := P.compare f b b rfl 0 1 (by simp [b])
    simpa [bitPrice] using h
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bounds (k : ℕ) :
      k * P.H f d.tensor ≤ k * d.price P.Δ + P.Δ d.support ∧
      k * d.price P.Δ ≤ k * P.H f d.tensor + P.Δ d.support := by
    let x := k * (Real.log d.size / Real.log 2)
    let m := ⌊x⌋₊
    have lo : (m : ℝ) ≤ x :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg k)
        (div_nonneg (Real.log_natCast_nonneg _) log2pos.le))
    have hi : x ≤ (↑(m + 1) : ℝ) := by simpa [m] using (Nat.lt_floor_add_one x).le
    have p : b.size ^ m ≤ d.size ^ k := by
      apply pow_le b.positive d.positive
      dsimp [b]
      exact (le_div_iff₀ log2pos).mp (by rw [mul_div_assoc]; exact lo)
    have q : d.size ^ k ≤ b.size ^ (m + 1) := by
      apply pow_le d.positive b.positive
      dsimp [b]
      exact (div_le_iff₀ log2pos).mp (by rw [mul_div_assoc]; exact hi)
    have lower := P.compare f b d rfl m k p
    have upper := P.compare f d b rfl k (m + 1) q
    rw [bitPrice] at lower
    rw [bitPrice, Nat.cast_add, Nat.cast_one] at upper
    rw [Nat.cast_add, Nat.cast_one] at hi
    have price : k * d.price P.Δ = x * P.Δ d.support := by
      unfold Label.price x
      ring
    rw [price]
    constructor
    · linarith [mul_le_mul_of_nonneg_right lo nonneg]
    · linarith [mul_le_mul_of_nonneg_right hi nonneg]
  exact le_antisymm (remove_slack _ _ _ (fun k => (bounds k).1))
    (remove_slack _ _ _ (fun k => (bounds k).2))

/-- Supply the diagonal law required by all existing certificate theorems. -/
def toFamily : Family n K F := ⟨P.Δ, P.H, P.mono, P.diagonal⟩

end BitFamily

#print axioms diagonal_truncation
#print axioms BitFamily.diagonal
#print axioms BitFamily.toFamily

end ATG
