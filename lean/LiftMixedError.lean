import LiftMixed
import LiftHigh

/-! Total error in two nested truncations. The high tail is a single
integer multiple of the requested power of two. Each remaining word
pays for exactly b factors before the outer sum over subsets. -/
namespace ATG.Lift
open ATG.Precision ATG.ModOrder Finset

variable {K : Type} [RCLike K] {b r C q G W : ℕ}

private theorem mix_rate (low : C+(G+2)*b ≤ W*r) :
    (2:ℝ)^b * (2^b * (2^G)^b * ((2^W)⁻¹)^r) ≤ ((2:ℝ)^C)⁻¹ := by
  rw [← mul_assoc,← mul_assoc,← pow_mul,← pow_add,← pow_add,
    inv_pow,← pow_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [add_mul] at low
  omega

private theorem mix_word (A P N : Fin b → K) (s : Finset (Fin b))
    (ha : ∀ i, ‖A i‖ ≤ 2^G) (big : ∀ i, ‖P i‖ ≤ 2^G)
    (small : ∀ i, ‖N i‖ ≤ ((2:ℝ)^W)⁻¹) :
    ‖word (fun i => A i + N i) P s -
      (∏ i ∈ s, P i) * retained (fun i => A (rest s i)) (fun i => N (rest s i)) r‖ ≤
      (2:ℝ)^b * (2^G)^b * ((2^W)⁻¹)^r := by
  have hc : s.card ≤ b := by simpa using card_le_univ s
  have hp : ‖∏ i ∈ s, P i‖ ≤ ((2:ℝ)^G)^s.card := by
    rw [norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => big i
  have he := discarded_bound (fun i => A (rest s i)) (fun i => N (rest s i)) r
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := G)) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    (fun i => ha _) (fun i => small _)
  rw [word,prod_subtype (p := fun i => i ∉ s) (univ \ s) (by simp),
    ← (rest s).prod_comp,← mul_sub,
    expand (fun i => A (rest s i)) (fun i => N (rest s i)) r,
    add_sub_cancel_left,norm_mul]
  apply (mul_le_mul hp he (norm_nonneg _) (by positivity)).trans
  calc
    _ = (2:ℝ)^(b-s.card) * (2^G)^(s.card+(b-s.card)) * ((2^W)⁻¹)^r := by
      rw [pow_add]
      ring
    _ ≤ _ := by
      rw [Nat.add_sub_of_le hc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)) (by positivity)

theorem mix_error (A P N : Fin b → K)
    (hz : ∀ i, ∃ z : ℤ, A i + N i = (z : K))
    (hp : ∀ i, ∃ z : ℤ, P i = (2:K)^q * z)
    (ha : ∀ i, ‖A i‖ ≤ 2^G) (big : ∀ i, ‖P i‖ ≤ 2^G)
    (small : ∀ i, ‖N i‖ ≤ ((2:ℝ)^W)⁻¹) (high : C ≤ q*r)
    (low : C+(G+2)*b ≤ W*r) :
    ∃ z : ℤ, ‖(∏ i, (A i + N i + P i)) - 2^C*z - mix A P N r‖ ≤ ((2:ℝ)^C)⁻¹ := by
  let T := (univ : Finset (Fin b)).powerset.filter (fun s => s.card < r)
  have count : T.card ≤ 2^b := by
    simpa using card_filter_le (univ : Finset (Fin b)).powerset (fun s => s.card < r)
  obtain ⟨z,he⟩ := discarded_multiple (fun i => A i + N i) P hz hp high
  refine ⟨z,?_⟩
  rw [expand (fun i => A i + N i) P r,he,add_sub_cancel_right,retained,mix,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun s _ =>
      mix_word (r := r) A P N s ha big small)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc : (T.card : ℝ) ≤ (2:ℝ)^b := by exact_mod_cast count
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (mix_rate low)

#print axioms mix_error
end ATG.Lift
