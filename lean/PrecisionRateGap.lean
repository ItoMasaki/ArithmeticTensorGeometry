import PrecisionGap

/-! A linear deficit dominates any fixed additive loss for a sufficiently
small relative tolerance. Shrinking the available sizes first lets us
reuse the fixed-block argument with unchanged costs and selector. -/
namespace ATG.Precision
open Filter Finset

variable {I : Type} [Fintype I] {width : I → ℝ} {delta : ℝ}
  {n : ℕ → ℕ} {sizes : ℕ → I → ℝ} {c l : ℕ → ℝ}

private theorem shrink_sizes (hw : ∀ i, 0 < width i) (hs : ∀ m i, 0 ≤ sizes m i)
    (growth : (fun m => ∑ i, sizes m i) =O[atTop] (fun m => (n m : ℝ)))
    {ε : ℝ} (he : 0 < ε)
    (fail : ∀ᶠ m in atTop, c m + l m * delta + ε * n m ≤ ∑ i, sizes m i * width i) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop, c m + l m * delta + ε/2 * n m ≤
      ∑ i, (1+η)⁻¹ * sizes m i * width i := by
  obtain ⟨B,hB⟩ := growth.bound
  let W := ∑ i, B * width i
  let η := (ε/2) / (|W|+1)
  have pos : 0 < η := by unfold η; positivity
  have room : η * W ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self W).trans
      (le_add_of_nonneg_right zero_le_one)) pos.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨η,pos,?_⟩
  filter_upwards [fail,hB] with m hm bound
  rw [Real.norm_of_nonneg (sum_nonneg fun i _ => hs m i),Real.norm_of_nonneg
    (Nat.cast_nonneg _)] at bound
  have total : (∑ i, sizes m i * width i) ≤ W * n m := by
    unfold W
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_right_comm B]
    exact mul_le_mul_of_nonneg_right
      ((single_le_sum (fun j _ => hs m j) (mem_univ i)).trans bound) (hw i).le
  simp only [mul_assoc,← mul_sum]
  rw [le_inv_mul_iff₀ (by positivity : 0 < 1+η)]
  have slack : c m + l m * delta + ε/2 * n m ≤ W * n m := by
    linarith only [hm,total,mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (n m))]
  linarith only [hm,mul_le_mul_of_nonneg_left slack pos.le,
    mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (n m))]

/-- A single tolerance and a single integer comparison suffice, even when
the allowed additive overhead depends arbitrarily on the tolerance. -/
theorem fixed_blocks_rate (overhead : ℝ → ℝ) (lattice : Bool)
    (hw : ∀ i, 0 < width i) (hd : 0 < delta) (grow : Tendsto n atTop atTop)
    (hs : ∀ m i, 0 ≤ sizes m i) (hc : ∀ m, 0 ≤ c m) (hl : ∀ m, 0 ≤ l m)
    (growth : (fun m => ∑ i, sizes m i) =O[atTop] (fun m => (n m : ℝ)))
    {ε : ℝ} (he : 0 < ε)
    (fail : ∀ᶠ m in atTop, c m + l m * delta + ε * n m ≤ ∑ i, sizes m i * width i) :
    ∃ (η : ℝ) (σ b : ℕ → ℕ) (t x : I → ℕ) (k : ℕ) (s : ℝ), 0 < η ∧
      Tendsto σ atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ m, b m ≤ n (σ m)) ∧
      (∀ᶠ m in atTop, ∀ i, (b m : ℝ) * t i ≤ sizes (σ m) i) ∧
      (∀ᶠ m in atTop, c (σ m) < (b m : ℝ) * s) ∧
      (∀ i, s ≤ (x i : ℝ) * width i) ∧
      (lattice = true → ∀ᶠ m in atTop, l (σ m) < (b m : ℝ) * k) ∧
      (lattice = false → k = 0) ∧
      ∀ i, (1+η) * ((x i : ℝ) * width i + (k : ℝ) * delta) + overhead η <
        ∑ j, (t j : ℝ) * width j := by
  obtain ⟨η,hη,small⟩ := shrink_sizes hw hs growth he fail
  let r := 1 + η
  have hr : 0 < r := by unfold r; positivity
  let W := ∑ i, width i
  obtain ⟨σ,b,t,x,k,s,hσ,hb,ble,fit,budget,hx,sel,ord,gap⟩ :=
    fixed_blocks (sizes := fun m i => r⁻¹ * sizes m i) ((overhead η + W) / r)
      lattice hw hd grow (fun m i => mul_nonneg (inv_pos.mpr hr).le (hs m i))
      hc hl (by simpa only [mul_sum] using growth.const_mul_left r⁻¹)
      (half_pos he) small
  refine ⟨η,σ,b,(fun i => ⌊r * (t i : ℝ)⌋₊),x,k,s,hη,hσ,hb,ble,?_,budget,hx,sel,ord,?_⟩
  · filter_upwards [fit] with m hm i
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg _)))
      (Nat.cast_nonneg (b m))).trans ?_
    rw [mul_left_comm]
    exact (le_inv_mul_iff₀ hr).mp (hm i)
  intro i
  have floor : r * (∑ j, (t j : ℝ) * width j) ≤
      (∑ j, (⌊r * (t j : ℝ)⌋₊ : ℝ) * width j) + W := by
    unfold W
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hw j).le
  have sep := mul_lt_mul_of_pos_left (gap i) hr
  rw [mul_add,mul_add,mul_div_cancel₀ _ hr.ne'] at sep
  change r * _ + _ < _
  linarith only [sep,floor]

#print axioms fixed_blocks_rate
end ATG.Precision
