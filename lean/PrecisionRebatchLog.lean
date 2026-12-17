import PrecisionRebatchMenu
import PrecisionRateLog

/-! Remove the auxiliary full-support branch. With 2^b copies of the
original menu, that branch contributes only 2^(-b) to the rescaled
mass. The common b-bit label on the target cancels the rescaling. -/
namespace ATG.Precision.Replicate
open ATG.ModOrder Finset Real Filter
open scoped Topology

variable {ι I : Type} [Fintype I]

theorem demand_copies (w : I → ℝ) (δ : ℝ) (t : I → ℕ) (b : ℕ) :
    demandCost (weights w δ b) (demands t b) = (b:ℝ)*δ + demandCost w t := by
  rw [demandCost,Fintype.sum_option,Fintype.sum_prod_type]
  change (b:ℝ)*δ + (∑ i : Fin (2^b), ∑ p, ((if i = 0 then t p else 0 : ℕ) : ℝ) * w p) = _
  simp [demandCost,ite_mul,sum_ite_irrel]

variable [Nonempty I]

private theorem price_copies (w : I → ℝ) {δ : ℝ} (hp : 0 < δ) (x : I → ℕ) (b : ℕ) :
    sumPrice (weights w δ b) (capacities x b) δ = (b:ℝ)*δ +
      δ * (log ((∑ i, (2:ℝ)^((x i:ℝ)*w i/δ)) + 1/(2:ℝ)^b) / log 2) := by
  rw [sumPrice,if_neg hp.ne',Fintype.sum_option,Fintype.sum_prod_type]
  simp only [capacities,weights,Nat.cast_zero,zero_mul,zero_div,rpow_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  let M := ∑ i, (2:ℝ)^((x i:ℝ)*w i/δ)
  have pos : 0 < M := sum_pos (fun _ _ => by positivity) univ_nonempty
  have eq : 1 + (2:ℝ)^b*M = (2:ℝ)^b*(M+1/(2:ℝ)^b) := by
    rw [mul_add,mul_div_cancel₀ _ (by positivity),add_comm]
  rw [eq,log_mul (by positivity) (by positivity),log_pow,add_div,
    mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',mul_add,mul_comm δ (b:ℝ)]

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq I]

theorem exact_of_replicas (S : I → Finset ι) (w : I → ℝ) (δ : ℝ) (hp : 0 < δ)
    (all : ∀ b, LogTest (supports S b) (weights w δ b) δ) : LogTest S w δ := by
  intro t x k rel
  let M := ∑ i, (2:ℝ)^((x i:ℝ)*w i/δ)
  have pos : 0 < M := sum_pos (fun _ _ => by positivity) univ_nonempty
  have tiny : Tendsto (fun b : ℕ => 1/(2:ℝ)^b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have limit : Tendsto (fun b : ℕ => M + 1/(2:ℝ)^b) atTop (𝓝 M) := by
    simpa only [add_zero] using tiny.const_add M
  rw [sumPrice,if_neg hp.ne']
  apply ge_of_tendsto ((((limit.log pos.ne').div_const (log 2)).const_mul δ).add_const
    ((k:ℝ)*δ))
  filter_upwards with b
  have h := all b _ _ k (copies S t x k b rel)
  rw [demand_copies,price_copies w hp,add_assoc] at h
  exact le_of_add_le_add_left h

#print axioms demand_copies
#print axioms exact_of_replicas
end ATG.Precision.Replicate
