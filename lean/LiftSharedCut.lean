import LiftSharedGrowth

noncomputable section
namespace ATG.Shared

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type) [∀ i, Fintype (B i)]
    {D : ℕ}

/-- At fixed depth the required noise rate is independent of the high
coefficient, block repetition count and position choices. -/
theorem discardRate (hd : 2 ≤ D) (l R n g H₀ C : ℕ) :
    ∃ β : ℕ, ∀ b M h r q cut : ℕ, 1 ≤ b → M ≤ H₀*b → h*(r-1) ≤ b →
      β*b ≤ q*(cut+1) →
      (D : ℝ)^(M+h*(r-1))*cap D b (weight B (2^(l+b)) R b) n g*
        (((D : ℝ)^q)⁻¹)^(cut+1) ≤ ((D : ℝ)^(C*b))⁻¹ := by
  have grow : Growth (fun b => cap D b (weight B (2^(l+b)) R b) n g) :=
    (Growth.geometric _ (by positivity)).mul
      (((weights B l R).mul (Growth.constant _ (by positivity))).succ.pow _)
  obtain ⟨L,hL⟩ := grow.rate hd
  refine ⟨H₀+1+L+C,fun b M h r q cut hb hm hr hq => ?_⟩
  have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have pos := lt_of_lt_of_le zero_lt_one one
  rw [inv_pow,← pow_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL b hb)
    (by positivity)) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ one (le_trans (by nlinarith only [hm,hr]) hq)

#print axioms discardRate
end ATG.Shared
