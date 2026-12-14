import LiftRadixSum

noncomputable section
namespace ATG.Radix
open Finset Budget

variable {I P : Type} [Fintype P] {B : Budget I}

structure Rules (B : Budget I) (P : Type) [Fintype P] where
  A : I → ℝ
  Z : I → ℤ
  h : ℕ
  r : ℕ
  low : ℕ
  high : ℕ
  U : ℝ
  ν : ℝ
  ε : ℝ
  τ : ℝ
  base : 2 ≤ B.D
  radix : ∀ i, (Z i : ℝ) = A i + B.N i
  grid : ∀ i, ∃ v : ℤ, (B.D : ℝ)^h * A i = v
  small : ∀ i, |B.N i| ≤ ν
  nn : 0 ≤ ν
  unit : ν ≤ 1
  one : 1 ≤ U
  cap : 0 ≤ B.cap
  nonneg : 0 ≤ ε
  discard : (B.D : ℝ)^(B.M+h*(r-1)) * B.cap * ν^(B.cut+1) ≤ τ
  precision : (B.D : ℝ)^B.hi * B.cap * ε ≤ τ
  groups : ∀ t q : Finset I,
    Group B.D P ((∏ i ∈ t, -A i) * ∏ i ∈ q, A i) low high U ε

namespace Rules
variable (R : Rules B P) {g : ℕ} {d u : ℤ} {s : Finset I}

include R in
theorem baseOne : (1 : ℝ) ≤ B.D := by
  have := R.base
  exact_mod_cast (show 1 ≤ B.D by omega)

theorem tau : 0 ≤ R.τ :=
  le_trans (mul_nonneg (mul_nonneg (by have := R.baseOne; exact
    (zpow_pos (lt_of_lt_of_le zero_lt_one this) _).le) R.cap) R.nonneg) R.precision

def Room (g : ℕ) (d u : ℤ) : Prop :=
  B.lo + (g : ℤ)*R.low ≤ d ∧ d + (g : ℤ)*R.high ≤ B.hi ∧
  |(u : ℝ)| * R.U^g ≤ B.cap

theorem basic (room : R.Room g d u) : B.lo ≤ d ∧ d ≤ B.hi ∧ |(u : ℝ)| ≤ B.cap := by
  have hl : 0 ≤ (g : ℤ)*R.low := by positivity
  have hh : 0 ≤ (g : ℤ)*R.high := by positivity
  obtain ⟨a,b,c⟩ := room
  exact ⟨by omega,by omega,(le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ R.one)).trans c⟩

theorem descend (room : R.Room (g+1) d u) {a : ℝ}
    (G : Group B.D P a R.low R.high R.U R.ε) (p : P) :
    R.Room g (d+G.e p) (u*G.v p) := by
  obtain ⟨lo,hi,cap⟩ := room
  obtain ⟨l,h⟩ := G.bounds p
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at lo hi
  refine ⟨by omega,by omega,?_⟩
  rw [Int.cast_mul,abs_mul,mul_assoc]
  rw [pow_succ'] at cap
  have hp := zero_le_one.trans R.one
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (G.size p) (pow_nonneg hp g)) (abs_nonneg _)).trans cap

theorem residual (s : Finset I) : |∏ i ∈ s, B.N i| ≤ R.ν^s.card := by
  rw [abs_prod,← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => R.small i

theorem tiny (room : R.Room g d u) (many : B.cut < s.card)
    (low : d < ((B.M+R.h*(R.r-1) : ℕ) : ℤ)) :
    B.Cert (B.term d u s) R.τ := by
  have hd := R.baseOne
  have hp := lt_of_lt_of_le zero_lt_one hd
  apply drop
  unfold term
  rw [abs_mul,abs_mul,abs_of_pos (zpow_pos hp _)]
  have h := zpow_le_zpow_right₀ hd low.le
  rw [zpow_natCast] at h
  exact (mul_le_mul (mul_le_mul h (R.basic room).2.2 (abs_nonneg _) (by positivity))
    ((R.residual s).trans (pow_le_pow_of_le_one R.nn R.unit many))
    (abs_nonneg _) (mul_nonneg (by positivity) R.cap)).trans R.discard

theorem process {a E : ℝ} (room : R.Room (g+1) d u)
    (G : Group B.D P a R.low R.high R.U R.ε)
    (next : ∀ p, B.Cert (B.term (d+G.e p) (u*G.v p) s) E) :
    B.Cert ((B.D : ℝ)^d * u * (a * ∏ i ∈ s, B.N i)) (R.τ + Fintype.card P * E) := by
  have hp := lt_of_lt_of_le zero_lt_one R.baseOne
  have eq : (∑ p, B.term (d+G.e p) (u*G.v p) s) =
      (B.D : ℝ)^d * u * ((∑ p, (B.D : ℝ)^G.e p * (G.v p : ℝ)) * ∏ i ∈ s, B.N i) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold term
    rw [zpow_add₀ hp.ne',Int.cast_mul]
    ring
  have cert := certSum univ _ (fun p _ => next p)
  rw [eq,card_univ] at cert
  apply cert.round
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (zpow_pos hp _)]
  have rem := (R.residual s).trans (pow_le_one₀ R.nn R.unit)
  have err := mul_le_mul G.error rem (abs_nonneg _) R.nonneg
  rw [mul_one] at err
  obtain ⟨_,hd,hu⟩ := R.basic room
  exact (mul_le_mul (mul_le_mul (zpow_le_zpow_right₀ R.baseOne hd) hu
    (abs_nonneg _) (by positivity)) err (by positivity)
    (mul_nonneg (by positivity) R.cap)).trans R.precision

#print axioms process
#print axioms tiny
end Rules
end ATG.Radix
