import ModCompose
import ModExact

/-! From one rational restriction to modular comparison.
Rounding after taking powers keeps one shared copy. We budget for the
local coefficient magnitudes, the number of sites and the contraction sum. -/

noncomputable section
namespace ATG.ModOrder
open Finset Filter

variable {a b h : ℕ} {x y : ℚ}

/-- Round down on the grid of mesh 2⁻ʰ, including at negative arguments. -/
def down (h : ℕ) (x : ℚ) : ℚ := (⌊x * 2^h⌋ : ℚ) / 2^h

theorem down_gap (h : ℕ) (x : ℚ) : Low h (x - down h x) := by
  have hp : 0 < (2 : ℚ)^h := by positivity
  have hx : down h x ≤ x := (div_le_iff₀ hp).mpr (Int.floor_le _)
  unfold Low
  rw [abs_of_nonneg (sub_nonneg.mpr hx), down, ← one_div, sub_le_iff_le_add,
    ← add_div, le_div_iff₀ hp, add_comm]
  exact (Int.lt_floor_add_one _).le

theorem down_size (h : ℕ) (hx : |x| ≤ 2^a) : |down h x| ≤ 2^a := by
  have hp : 0 < (2 : ℚ)^h := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  refine abs_le.mpr ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have ht : -((2 : ℤ)^a) * 2^h ≤ ⌊x * 2^h⌋ := by
      apply Int.le_floor.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right hl hp.le
    exact_mod_cast ht
  · exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hu hp.le)

theorem down_height (hx : |x| ≤ 2^a) (ha : a ≤ h) : Height h (down h x) :=
  ⟨(down_size h hx).trans (pow_le_pow_right₀ (by norm_num) ha),
    ⌊x * 2^h⌋, div_mul_cancel₀ _ (by positivity)⟩

private theorem mul_gap (hx : Low (a+b) x) (hy : |y| ≤ 2^a) : Low b (y*x) := by
  unfold Low at *
  rw [abs_mul]
  apply (mul_le_mul hy hx (abs_nonneg _) (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

private theorem prod_size {ι : Type} (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i, |f i| ≤ 2^a) : |∏ i ∈ s, f i| ≤ 2^(s.card * a) := by
  rw [abs_prod, Nat.mul_comm, pow_mul, ← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hf i)

/-- Each site costs at most a bits for multiplication and one bit for addition. -/
theorem prod_gap {ι : Type} (s : Finset ι) {f g : ι → ℚ}
    (hf : ∀ i, |f i| ≤ 2^a) (hg : ∀ i, |g i| ≤ 2^a)
    (he : ∀ i, Low (s.card * (a+1) + b) (f i - g i)) :
    Low b ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using Low.zero b
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    rw [card_insert_of_not_mem hi, Nat.add_mul, one_mul] at he
    have h₁ := mul_gap (ih (b := a + (b+1)) (fun j => (he j).mono (by omega))) (hf i)
    have h₂ := mul_gap ((he i).mono (b := s.card * a + (b+1))
      (by rw [Nat.mul_add]; omega)) (prod_size s hg)
    convert h₁.add h₂ using 1
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [DecidableEq ι] in
private theorem map_size (f : Maps A B Unit) :
    ∃ a : ℕ, ∀ i j x y, |f i j x y| ≤ 2^a := by
  let val : (Σ i, A i × B i) → ℚ := fun p => |f p.1 () p.2.1 p.2.2|
  obtain ⟨M, hM⟩ := (Set.finite_range val).bddAbove
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℚ) < 2)
  refine ⟨a, fun i j x y => ?_⟩
  cases j
  exact le_trans (hM (Set.mem_range_self (f := val) ⟨i, x, y⟩)) ha.le

def rounded {J : Type} (h : ℕ) (f : Maps A B J) : Maps A B J :=
  fun i j x y => down h (f i j x y)

omit [∀ i, Fintype (A i)] in
/-- A finite estimate for the single-copy contraction. Only low errors arise. -/
theorem round_run {J : Type} [Fintype J] [Unique J] {f : Maps A B J} {Y : Tensor B}
    {k c : ℕ} (size : Fintype.card (Key B) ≤ 2^k)
    (hf : ∀ i j x y, |f i j x y| ≤ 2^a) (hy : ∀ y, |Y y| ≤ 2^b)
    (budget : Fintype.card ι * (a+1) + (b + (k+c)) ≤ h) (x : Key A) :
    Low c (run f Y x - run (rounded h f) Y x) := by
  simp only [run, Fintype.sum_unique, ← sum_sub_distrib]
  apply Low.sum size
  intro y
  rw [← sub_mul, mul_comm]
  apply mul_gap _ (hy y)
  apply prod_gap _ (fun i => hf i default (x i) (y i))
    (fun i => down_size h (hf i default (x i) (y i)))
  intro i
  rw [card_univ]
  exact (down_gap h _).mono budget

/-- Rationals in a single exact restriction can have arbitrary denominators.
The height rate of the rounded maps depends on the requested precision. -/
theorem Rel.of_rational {X : Tensor A} {Y : Tensor B} {f : Maps A B Unit}
    (hx : Dyadic X) (hy : Dyadic Y) (eq : run f Y = X) :
    Rel X Y := by
  refine ⟨hx, hy, ?_⟩
  obtain ⟨a, ha⟩ := map_size f
  obtain ⟨b, hb⟩ := hy
  intro r _ c _
  let m := ∑ i, Fintype.card (B i)
  let K := Fintype.card ι * (a+1) + (b + (m+c)) + a
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have size : ∀ i j x y, |liftMaps f n i j x y| ≤ 2^(a*n) := by
    intro i j x y
    have p := prod_size univ fun k : Fin n => ha i (j k) (x k) (y k)
    rw [card_univ, Fintype.card_fin, Nat.mul_comm] at p
    exact p
  have val : ∀ y, |power Y n y| ≤ 2^(b*n) := by
    intro y
    have p := prod_size univ fun k : Fin n => (hb (fun i => y i k)).1
    rw [card_univ, Fintype.card_fin, Nat.mul_comm] at p
    exact p
  have budget : Fintype.card ι * (a*n+1) + (b*n + (m*n+c*n)) ≤ K*n := by
    unfold K
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_mul, one_mul,
      Nat.add_mul b, Nat.add_mul m]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)) _).trans
      (Nat.le_add_right _ _)
  refine ⟨Fin n → Unit, inferInstance, rounded (K*n) (liftMaps f n), ?_, ?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_unit, one_pow]
    exact Nat.one_le_two_pow
  · exact fun i j x y => down_height (size i j x y) (Nat.mul_le_mul_right n (Nat.le_add_left a _))
  · rw [← eq, ← run_power]
    intro x
    exact ⟨0, _, High.zero _, round_run (key_size B n) size val budget x, by ring⟩

#print axioms down_gap
#print axioms down_size
#print axioms down_height
#print axioms prod_gap
#print axioms round_run
#print axioms Rel.of_rational
end ATG.ModOrder
