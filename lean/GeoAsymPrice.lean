import GeoAsymData

/-! The price per unit of full width and its stability under perturbing
the six normalized distances. Only the largest side capacity enters
the Lipschitz constant for the supply term. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset Real

theorem asym_quote (P : Cuts (Fin 4)) (pos : 0 < width P.w univ) (d : Fin 4 → ℕ)
    (k : ℕ) (a b : ℝ) :
    P.quoteSupply Clifford.S (asymBits d) k - diagonalCost P a b =
      width P.w univ * asymPrice d k a b (fun i j => cutDistance P i j / width P.w univ) := by
  rw [Cuts.quoteSupply,sumPrice,if_neg pos.ne',asymPrice,mul_sub,mul_add,add_comm,
    mul_comm (k:ℝ)]
  congr 1
  · simp +decide [Fin.sum_univ_succ,asymBits,Clifford.S,asymSides,
      cutDistance,Matrix.cons_val,← mul_div_assoc,add_assoc]
    ring_nf
  · rw [diagonalCost,mul_add,← mul_div_assoc,mul_div_cancel₀ _ pos.ne',
      ← mul_div_assoc,mul_div_cancel₀ _ pos.ne']

/-- Shift every exponent by a common upper bound on its increase.
The two idle branches are covered because the shift is nonnegative. -/
theorem asym_log_shift (d : Fin 4 → ℕ) {s t : Fin 4 → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ i, (d i : ℝ) * (s i - t i) ≤ z) :
    log ((∑ i, (2:ℝ) ^ ((d i : ℝ) * s i)) + 2) / log 2 ≤
    log ((∑ i, (2:ℝ) ^ ((d i : ℝ) * t i)) + 2) / log 2 + z := by
  have two : (0:ℝ) < 2 := by norm_num
  have base : (1:ℝ) ≤ 2 := by norm_num
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  have shifted : (∑ i, (2:ℝ) ^ ((d i : ℝ) * s i)) + 2 ≤
      ((∑ i, (2:ℝ) ^ ((d i : ℝ) * t i)) + 2) * 2 ^ z := by
    rw [add_mul,sum_mul]
    refine add_le_add (sum_le_sum fun i _ => ?_)
      (le_mul_of_one_le_right two.le (one_le_rpow base hz))
    rw [← rpow_add two]
    exact rpow_le_rpow_of_exponent_le base (by linarith only [h i])
  have price := div_le_div_of_nonneg_right (log_le_log (by positivity) shifted) lp.le
  rw [log_mul (by positivity) (by positivity),log_rpow two,add_div,
    mul_div_cancel_right₀ _ lp.ne'] at price
  exact price

theorem asym_price_lipschitz (d : Fin 4 → ℕ) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {D E : Fin 4 → Fin 4 → ℝ} {M ε : ℝ}
    (hd : ∀ i, (d i : ℝ) ≤ M) (he : 0 ≤ ε) (h : ∀ i j, |D i j - E i j| ≤ ε) :
    |asymPrice d k a b D - asymPrice d k a b E| ≤ (M + a + b) * ε := by
  have hz := mul_nonneg (le_trans (Nat.cast_nonneg _) (hd 0)) he
  have hs (i : Fin 4) : |asymSides D i - asymSides E i| ≤ ε := by
    fin_cases i
    · exact h 0 1
    · exact h 0 3
    · exact h 1 2
    · exact h 2 3
  have cap (i : Fin 4) : |(d i : ℝ) * (asymSides D i - asymSides E i)| ≤ M * ε := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (hd i) (hs i) (abs_nonneg _) ((Nat.cast_nonneg _).trans (hd i))
  have p := asym_log_shift d hz (fun i => (abs_le.mp (cap i)).2)
  have q := asym_log_shift d (s := asymSides E) (t := asymSides D) hz
    (fun i => by linarith only [(abs_le.mp (cap i)).1])
  have u := abs_le.mp (h 0 2)
  have v := abs_le.mp (h 1 3)
  rw [abs_le,asymPrice,asymPrice]
  constructor
  · linarith only [q,mul_le_mul_of_nonneg_left u.2 ha,mul_le_mul_of_nonneg_left v.2 hb]
  · linarith only [p,mul_le_mul_of_nonneg_left u.1 ha,mul_le_mul_of_nonneg_left v.1 hb]

#print axioms asym_quote
#print axioms asym_log_shift
#print axioms asym_price_lipschitz
end ATG.Geo
