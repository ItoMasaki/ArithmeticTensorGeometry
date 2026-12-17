import PrecisionRatePoint

/-! Finite numerical separation for insertion. Doubling or deleting a
single exponent detects a multiplicative error in either direction.
The resulting polynomial comparison uses only natural multiplicities. -/
noncomputable section
namespace ATG.Precision
open Finset

variable {I : Type}

def amplifyBase [Fintype I] (g : I → ℝ) (e : ℕ) : ℝ := ∏ i, (g i)^e

def amplifyVariant [Fintype I] [DecidableEq I] (g : I → ℝ) (e : ℕ) (j : I × Bool) : ℝ :=
  ∏ i, (g i)^(if i = j.1 then (if j.2 then 2*e else 0) else e)

private def factor (g : I → ℝ) (e : ℕ) (j : I × Bool) : ℝ :=
  if j.2 then (g j.1)^e else ((g j.1)^e)⁻¹

private theorem factor_pos {g : I → ℝ} (hg : ∀ i, 0 < g i) (e : ℕ) (j : I × Bool) :
    0 < factor g e j := by
  unfold factor
  split
  · exact pow_pos (hg _) _
  · exact inv_pos.mpr (pow_pos (hg _) _)

private theorem detect {f g : I → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    {σ : ℝ} (hσ : 0 < σ) (e : ℕ)
    (bad : ∃ i, (1+σ)*f i ≤ g i ∨ (1+σ)*g i ≤ f i) :
    ∃ j, (1+σ)^e * factor f e j ≤ factor g e j := by
  obtain ⟨i,more|less⟩ := bad
  · refine ⟨(i,true),?_⟩
    change (1+σ)^e * (f i)^e ≤ (g i)^e
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (hf i).le) more _
  · refine ⟨(i,false),?_⟩
    change (1+σ)^e * ((f i)^e)⁻¹ ≤ ((g i)^e)⁻¹
    rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos (hf i) _),
      le_inv_mul_iff₀ (pow_pos (hg i) _),mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (hg i).le) less _

variable [Fintype I] [DecidableEq I]

private theorem factor_sum (g : I → ℝ) (hg : ∀ i, 0 < g i) (e : ℕ) (M : I × Bool → ℕ) :
    (∑ j, (M j : ℝ) * amplifyVariant g e j) =
      (∑ j, (M j : ℝ) * factor g e j) * amplifyBase g e := by
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  apply congrArg ((M j:ℝ) * ·)
  calc
    _ = ∏ i, ((if i = j.1 then factor g e j else 1) * (g i)^e) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases eq : i = j.1
      · subst i
        rw [if_pos rfl,if_pos rfl]
        unfold factor
        split
        · rw [two_mul,pow_add]
        · rw [pow_zero,inv_mul_cancel₀ (pow_pos (hg _) _).ne']
      · rw [if_neg eq,if_neg eq,one_mul]
    _ = _ := by rw [prod_mul_distrib,prod_ite_eq',if_pos (mem_univ _)]; rfl

variable [Nonempty I]

/-- The same positive integer scale and multiplicities separate f from
every positive g with a multiplicative discrepancy at any coordinate.
A factor of two at f leaves room for the rounding step. -/
theorem amplify_separation (f : I → ℝ) (hf : ∀ i, 0 < f i) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (e L : ℕ) (M : I × Bool → ℕ), 0 < L ∧
      2 * (∑ j, (M j : ℝ) * amplifyVariant f e j) < (L : ℝ) * amplifyBase f e ∧
      ∀ g : I → ℝ, (∀ i, 0 < g i) → (∃ i, (1+σ)*f i ≤ g i ∨ (1+σ)*g i ≤ f i) →
        (L : ℝ) * amplifyBase g e < ∑ j, (M j : ℝ) * amplifyVariant g e j := by
  let s := Fintype.card I
  have hs : 0 < s := Fintype.card_pos
  obtain ⟨e,large⟩ := pow_unbounded_of_one_lt (16 * (s:ℝ)) (show 1 < 1 + σ by linarith)
  obtain ⟨a,_,hm⟩ := univ.exists_max_image (factor f e) univ_nonempty
  obtain ⟨N,hN⟩ := exists_nat_gt (factor f e a)
  have hN' : (0:ℝ) < N := (factor_pos hf e a).trans hN
  have posN : 0 < N := Nat.cast_pos.mp hN'
  -- Each weighted ratio at f lies strictly between N and 2N.
  let M (j : I × Bool) := ⌊(N:ℝ) / factor f e j⌋₊ + 1
  have bounds (j) : (N:ℝ) < M j * factor f e j ∧ M j * factor f e j < 2 * (N:ℝ) := by
    have hj := factor_pos hf e j
    simp only [M,Nat.cast_add,Nat.cast_one]
    refine ⟨(div_lt_iff₀ hj).mp (Nat.lt_floor_add_one _),?_⟩
    have lo := (le_div_iff₀ hj).mp (Nat.floor_le (div_nonneg hN'.le hj.le))
    rw [add_mul,one_mul]
    linarith [(hm j (mem_univ j)).trans_lt hN]
  refine ⟨e,16*s*N,M,by positivity,?_,?_⟩
  · rw [factor_sum f hf,← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (prod_pos fun i _ => pow_pos (hf i) _)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) (fun j _ => (bounds j).2.le)) (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    change 2 * ((↑(s*2) : ℝ) * (2 * N)) < ↑(16*s*N)
    push_cast
    nlinarith [mul_pos (Nat.cast_pos.mpr hs : (0:ℝ) < s) hN']
  intro g hg bad
  rw [factor_sum g hg]
  apply mul_lt_mul_of_pos_right _ (prod_pos fun i _ => pow_pos (hg i) _)
  obtain ⟨j,hj⟩ := detect hf hg hσ e bad
  apply lt_of_lt_of_le _ (single_le_sum
    (fun k _ => mul_nonneg (Nat.cast_nonneg (M k)) (factor_pos hg e k).le) (mem_univ j))
  calc
    _ = 16 * (s:ℝ) * N := by push_cast; rfl
    _ < (1+σ)^e * N := mul_lt_mul_of_pos_right large hN'
    _ ≤ (1+σ)^e * (M j * factor f e j) :=
      mul_le_mul_of_nonneg_left (bounds j).1.le (by positivity)
    _ = M j * ((1+σ)^e * factor f e j) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)

#print axioms amplify_separation
end ATG.Precision
