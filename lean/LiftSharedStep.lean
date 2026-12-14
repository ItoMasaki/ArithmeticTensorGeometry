import LiftSharedSchedule

noncomputable section
namespace ATG.Shared
open Finset ATG.Radix Schedule Budget

variable {I P : Type} [Fintype P] {B : Budget I} {S : Schedule P}
  {R : Rules B P} {v : Values I P} {g : ℕ} {s : Finset I} {d u : ℤ}

theorem tiny (S : Schedule P) (room : R.Room g d u) (many : B.cut < s.card)
    (low : d < ((B.M+R.h*(R.r-1) : ℕ) : ℤ)) :
    S.Near (B.term d u s) 0 R.τ := by
  have hd := R.baseOne
  have hp := lt_of_lt_of_le zero_lt_one hd
  refine ⟨0,?_⟩
  rw [Int.cast_zero,mul_zero,zero_add,sub_zero]
  unfold term
  rw [abs_mul,abs_mul,abs_of_pos (zpow_pos hp _)]
  have h := zpow_le_zpow_right₀ hd low.le
  rw [zpow_natCast] at h
  exact (mul_le_mul (mul_le_mul h (R.basic room).2.2 (abs_nonneg _) (by positivity))
    ((R.residual s).trans (pow_le_pow_of_le_one R.nn R.unit many))
    (abs_nonneg _) (mul_nonneg (by positivity) R.cap)).trans R.discard

theorem process {a E : ℝ} (Y : P → ℝ) (room : R.Room (g+1) d u)
    (G : Group B.D P a R.low R.high R.U R.ε)
    (next : ∀ p, S.Near (B.term (d+G.e p) (u*G.v p) s) ((u:ℝ)*Y p) E) :
    S.Near ((B.D : ℝ)^d * u * (a * ∏ i ∈ s, B.N i)) ((u:ℝ)* ∑ p, Y p) (R.τ + Fintype.card P * E) := by
  have hp := lt_of_lt_of_le zero_lt_one R.baseOne
  have eq : (∑ p, B.term (d+G.e p) (u*G.v p) s) =
      (B.D : ℝ)^d * u * ((∑ p, (B.D : ℝ)^G.e p * (G.v p : ℝ)) * ∏ i ∈ s, B.N i) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold term
    rw [zpow_add₀ hp.ne',Int.cast_mul]
    ring
  have cert := sumNear univ _ _ (fun p _ => next p)
  rw [eq,card_univ,← mul_sum] at cert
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
end ATG.Shared
