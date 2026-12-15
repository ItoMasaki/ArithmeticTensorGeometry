import GeoCapacity

/-! Logarithmic cut prices, including the branch tag and selector.
The zero tensor has price zero. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def price (L : Finset ι) (X : Based ι) : ℝ := bits (max 1 (capacity L X))

theorem price_mono (L : Finset ι) : Monotone (price L) := by
  intro X Y h
  unfold price bits
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  exact log_le_log (by exact_mod_cast (show 0 < max 1 (capacity L X) by omega))
    (by exact_mod_cast max_le_max le_rfl (monotone_capacity L h))

omit [Nonempty ι] in
theorem price_nonneg (L : Finset ι) (X : Based ι) : 0 ≤ price L X :=
  bits_nonneg _ (by omega)

theorem bits_pow (k : ℕ) : bits (2^k) = k := by
  unfold bits
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _
    (log_pos (by norm_num : (1:ℝ) < 2)).ne']

variable [Fintype I] (L : Finset ι) (S : I → Finset ι)

theorem price_target [DecidableEq I] (t : I → ℕ) :
    price L (target S t) = ∑ i, if Cross L (S i) then (t i : ℝ) else 0 := by
  rw [price,target_capacity,max_eq_right (Nat.one_le_pow _ _ (by decide)),bits_pow]
  simp only [Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero]

variable [Nonempty I]

def branches (x : I → ℕ) : ℕ := ∑ i, 2^(if Cross L (S i) then x i else 0)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem branches_pos (x : I → ℕ) : 0 < branches L S x := by
  exact sum_pos (fun _ _ => by positivity) univ_nonempty

theorem price_supply (hc : Cross L univ) (x : I → ℕ) (k : ℕ) :
    price L (supply S x k) = bits (branches L S x) + k := by
  have pos := branches_pos L S x
  rw [price,supply_capacity L S hc]
  change bits (max 1 (2^k * branches L S x)) = _
  rw [max_eq_right (Nat.succ_le_of_lt (by positivity)),add_comm,← bits_pow k]
  unfold bits
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]

#print axioms price_target
#print axioms price_supply
end ATG.Geo
