import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact dyadic budgets for modular comparisons. A height bound controls
both magnitude and denominator. Multiplying by a coefficient of height a
can cost a bits on each error side. Only the low side pays for summation. -/
namespace ATG.ModOrder

def Height (h : ℕ) (x : ℚ) : Prop :=
  |x| ≤ (2 : ℚ)^h ∧ ∃ z : ℤ, x * 2^h = z

def High (h : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x = 2^h * z

def Low (h : ℕ) (x : ℚ) : Prop := |x| ≤ ((2 : ℚ)^h)⁻¹

variable {a b h k : ℕ} {x y : ℚ} {ι : Type*} [Fintype ι] {f : ι → ℚ}

private theorem sum_bound {B : ℚ} (hB : 0 ≤ B) (size : Fintype.card ι ≤ 2^k)
    (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 2^k * B := by
  have hcard : (Fintype.card ι : ℚ) ≤ (2 : ℚ)^k := by exact_mod_cast size
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => hf i
    _ = (Fintype.card ι : ℚ) * B := by simp
    _ ≤ 2^k * B := mul_le_mul_of_nonneg_right hcard hB

theorem Height.zero (h : ℕ) : Height h 0 :=
  ⟨by rw [abs_zero]; positivity, 0, by simp⟩

theorem Height.one (h : ℕ) : Height h 1 :=
  ⟨by rw [abs_one]; exact one_le_pow₀ (by norm_num), 2^h, by simp⟩

theorem Height.mono (hx : Height a x) (le : a ≤ b) : Height b x := by
  obtain ⟨hm, z, hz⟩ := hx
  refine ⟨hm.trans (pow_le_pow_right₀ (by norm_num) le), ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  use z * 2^n
  push_cast
  rw [pow_add, ← mul_assoc, hz]

theorem Height.mul (hx : Height a x) (hy : Height b y) : Height (a+b) (x*y) := by
  obtain ⟨hm, z, hz⟩ := hx
  obtain ⟨hn, w, hw⟩ := hy
  refine ⟨?_, z * w, ?_⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul hm hn (abs_nonneg _) (by positivity)
  · push_cast
    rw [pow_add, mul_mul_mul_comm, hz, hw]

theorem Height.prod (hf : ∀ i, Height h (f i)) :
    Height (Fintype.card ι * h) (∏ i, f i) := by
  classical
  suffices ∀ s : Finset ι, Height (s.card * h) (∏ i ∈ s, f i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Height.one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_not_mem hi, Nat.add_mul, one_mul,
      Nat.add_comm]
    exact (hf i).mul ih

theorem Height.sum (size : Fintype.card ι ≤ 2^k) (hf : ∀ i, Height h (f i)) :
    Height (h+k) (∑ i, f i) := by
  choose z hz using fun i => (hf i).2
  refine ⟨?_, (∑ i, z i) * 2^k, ?_⟩
  · rw [pow_add, mul_comm]
    exact sum_bound (by positivity) size fun i => (hf i).1
  · push_cast
    rw [pow_add, ← mul_assoc, Finset.sum_mul]
    simp_rw [hz]

theorem High.zero (h : ℕ) : High h 0 := ⟨0, by simp⟩

theorem High.mono (hx : High a x) (le : b ≤ a) : High b x := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  use 2^n * z
  push_cast
  rw [hz, pow_add, mul_assoc]

theorem High.add (hx : High h x) (hy : High h y) : High h (x+y) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hy
  exact ⟨z + w, by rw [hz, hw, Int.cast_add, mul_add]⟩

theorem High.scale (hx : High (a+b) x) (hy : Height a y) : High b (y*x) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨_, w, hw⟩ := hy
  use w * z
  rw [Int.cast_mul, ← hw, hz, pow_add]
  ring

theorem High.sum (hf : ∀ i, High h (f i)) : High h (∑ i, f i) := by
  choose z hz using hf
  use ∑ i, z i
  rw [Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hz i

theorem Low.zero (h : ℕ) : Low h 0 := by
  unfold Low
  rw [abs_zero]
  positivity

theorem Low.mono (hx : Low a x) (le : b ≤ a) : Low b x :=
  le_trans hx (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) le))

private theorem cancel (a b : ℕ) :
    (2 : ℚ)^a * (2^(a+b))⁻¹ = (2^b)⁻¹ := by
  rw [pow_add]
  field_simp

theorem Low.scale (hx : Low (a+b) x) (hy : Height a y) : Low b (y*x) := by
  unfold Low
  rw [abs_mul, ← cancel a b]
  exact mul_le_mul hy.1 hx (abs_nonneg _) (by positivity)

theorem Low.add (hx : Low (b+1) x) (hy : Low (b+1) y) : Low b (x+y) := by
  unfold Low at *
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← two_mul, Nat.add_comm b 1]
  simpa using (cancel 1 b).le

theorem Low.sum (size : Fintype.card ι ≤ 2^k) (hf : ∀ i, Low (k+b) (f i)) :
    Low b (∑ i, f i) := by
  unfold Low
  rw [← cancel k b]
  exact sum_bound (by positivity) size hf

#print axioms Height.zero
#print axioms Height.one
#print axioms Height.mono
#print axioms Height.mul
#print axioms Height.prod
#print axioms Height.sum
#print axioms High.zero
#print axioms High.mono
#print axioms High.add
#print axioms High.scale
#print axioms High.sum
#print axioms Low.zero
#print axioms Low.mono
#print axioms Low.add
#print axioms Low.scale
#print axioms Low.sum

end ATG.ModOrder
