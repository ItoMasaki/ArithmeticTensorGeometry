import ModTrans
import PrecisionNoise

/-! Dyadic approximation of real local maps with an explicit finite error
budget for the two contraction sums and all tensor factors. -/
noncomputable section
namespace ATG.ModOrder
open Finset

variable {a b h : ℕ}

private theorem real_grid {x : ℝ} (hx : |x| ≤ 2^a) (ha : a ≤ h) :
    ∃ z : ℚ, Height h z ∧ |(z : ℝ)| ≤ 2^a ∧ |x - z| ≤ ((2 : ℝ)^h)⁻¹ := by
  let v := ⌊x * 2^h⌋
  let z : ℚ := (v : ℚ) / 2^h
  have hp : 0 < (2 : ℝ)^h := by positivity
  have hcast : (z : ℝ) = (v : ℝ) / 2^h := by simp [z]
  have hz : (z : ℝ) ≤ x := by
    rw [hcast, div_le_iff₀ hp]
    exact Int.floor_le _
  have hs : |(z : ℝ)| ≤ 2^a := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    refine abs_le.mpr ⟨?_, hz.trans hu⟩
    rw [hcast, le_div_iff₀ hp]
    have ht : -((2 : ℤ)^a) * 2^h ≤ v := by
      apply Int.le_floor.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right hl hp.le
    exact_mod_cast ht
  have hq : |z| ≤ 2^a := by exact_mod_cast hs
  refine ⟨z, ⟨hq.trans (pow_le_pow_right₀ (by norm_num) ha), v,
    div_mul_cancel₀ _ (by positivity)⟩, hs, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hz), hcast, ← one_div, sub_le_iff_le_add,
    ← add_div, le_div_iff₀ hp, add_comm]
  exact (Int.lt_floor_add_one _).le

private theorem real_scale {x y : ℝ} (hy : |y| ≤ 2^a)
    (hx : |x| ≤ ((2 : ℝ)^(a+b))⁻¹) : |y*x| ≤ ((2 : ℝ)^b)⁻¹ := by
  rw [abs_mul]
  apply (mul_le_mul hy hx (abs_nonneg _) (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

private theorem real_sum {I : Type} [Fintype I] {f : I → ℝ} (count : Fintype.card I ≤ 2^a)
    (hf : ∀ i, |f i| ≤ ((2 : ℝ)^(a+b))⁻¹) : |∑ i, f i| ≤ ((2 : ℝ)^b)⁻¹ := by
  have hc : (Fintype.card I : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast count
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, ((2 : ℝ)^(a+b))⁻¹ := sum_le_sum fun i _ => hf i
    _ ≤ ((2 : ℝ)^b)⁻¹ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← abs_of_nonneg
        (show 0 ≤ (Fintype.card I : ℝ) * ((2 : ℝ)^(a+b))⁻¹ by positivity)]
      exact real_scale (a := a) (by rwa [abs_of_nonneg (by positivity)])
        (by rw [abs_of_nonneg (by positivity)])

private theorem real_prod {I : Type} (s : Finset I) {f g : I → ℝ}
    (hf : ∀ i, |f i| ≤ 2^a) (hg : ∀ i, |g i| ≤ 2^a)
    (he : ∀ i, |f i - g i| ≤ ((2 : ℝ)^h)⁻¹)
    (budget : s.card * (a+1) + b ≤ h) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ((2 : ℝ)^b)⁻¹ := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi, Nat.add_mul, one_mul] at budget
    have tail : |∏ j ∈ s, g j| ≤ 2^(s.card * a) := by
      rw [abs_prod, Nat.mul_comm, pow_mul, ← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hg j
    have h₁ := real_scale (hf i) (ih (b := a + (b+1)) (by omega))
    have h₂ := real_scale (b := b+1) tail ((he i).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by rw [Nat.mul_add] at budget; omega))))
    rw [prod_insert hi, prod_insert hi]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (∏ j ∈ s, g j) * (f i - g i) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← two_mul, pow_succ]
    exact le_of_eq (by field_simp; ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {J : Type} [Fintype J]

abbrev RealMaps (A B : ι → Type) (J : Type) := (i : ι) → J → A i → B i → ℝ

def runReal (f : RealMaps A B J) (Y : Tensor B) : Key A → ℝ :=
  fun x => ∑ u, ∑ y : Key B, (∏ i, f i u (x i) (y i)) * (Y y : ℝ)

/-- A single dyadic grid suffices simultaneously for all output entries. -/
theorem round_real {k j d : ℕ} {f : RealMaps A B J} {Y : Tensor B}
    (size : Fintype.card (Key B) ≤ 2^k) (copies : Fintype.card J ≤ 2^j)
    (hf : ∀ i u x y, |f i u x y| ≤ 2^a) (hy : ∀ y, Height b (Y y))
    (budget : Fintype.card ι * (a+1) + (b + (k + (j + d))) ≤ h) (ha : a ≤ h) :
    ∃ g : Maps A B J, Bounded h g ∧
      ∀ x, |runReal f Y x - (run g Y x : ℝ)| ≤ ((2 : ℝ)^d)⁻¹ := by
  choose g hg gs ge using fun i u x y => real_grid (hf i u x y) ha
  refine ⟨g, hg, ?_⟩
  intro x
  simp only [runReal, run, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, ← sum_sub_distrib]
  apply real_sum copies
  intro u
  apply real_sum size
  intro y
  rw [← sub_mul, mul_comm]
  have hY : |(Y y : ℝ)| ≤ 2^b := by exact_mod_cast (hy y).1
  apply real_scale hY
  exact real_prod univ (fun i => hf i u (x i) (y i)) (fun i => gs i u (x i) (y i))
    (fun i => ge i u (x i) (y i)) (by simpa using budget)

#print axioms round_real
end ATG.ModOrder
