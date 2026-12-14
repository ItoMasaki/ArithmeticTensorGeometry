import LiftSharedCopies

/-! At fixed block and depth all pre-rounding factors admit exponential
bounds. Their rates are independent of the requested fractional digits. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Radix

def Growth (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ b : ℕ, 1 ≤ b → 0 ≤ f b ∧ f b ≤ c^b

namespace Growth
variable {f g : ℕ → ℝ}

theorem constant (c : ℝ) (hc : 0 ≤ c) : Growth (fun _ => c) := by
  refine ⟨c+1,by positivity,fun b hb => ⟨hc,?_⟩⟩
  simpa using (show c ≤ (c+1)^1 by simp).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ c+1) hb)

theorem geometric (c : ℝ) (hc : 0 ≤ c) : Growth (fun b => c^b) :=
  ⟨c,hc,fun _ _ => ⟨by positivity,le_rfl⟩⟩

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun b => f b * g b) := by
  obtain ⟨c,hc,p⟩ := hf
  obtain ⟨d,hd,q⟩ := hg
  refine ⟨c*d,by positivity,fun b hb => ?_⟩
  rw [mul_pow]
  exact ⟨mul_nonneg (p b hb).1 (q b hb).1,
    mul_le_mul (p b hb).2 (q b hb).2 (q b hb).1 (by positivity)⟩

theorem succ (hf : Growth f) : Growth (fun b => 1 + f b) := by
  obtain ⟨c,hc,p⟩ := hf
  refine ⟨2*(1+c),by positivity,fun b hb => ⟨add_nonneg zero_le_one (p b hb).1,?_⟩⟩
  have a := one_le_pow₀ (n := b) (show 1 ≤ 1+c by linarith)
  have d := (p b hb).2.trans (pow_le_pow_left₀ hc (show c ≤ 1+c by linarith) b)
  have t : (2 : ℝ) ≤ 2^b := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  rw [mul_pow]
  exact (show 1 + f b ≤ 2*(1+c)^b by linarith).trans
    (mul_le_mul_of_nonneg_right t (by positivity))

theorem pow (hf : Growth f) (n : ℕ) : Growth (fun b => (f b)^n) := by
  obtain ⟨c,hc,p⟩ := hf
  refine ⟨c^n,by positivity,fun b hb => ⟨pow_nonneg (p b hb).1 _,?_⟩⟩
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (p b hb).1 (p b hb).2 _

theorem rate (hf : Growth f) {D : ℕ} (hd : 2 ≤ D) :
    ∃ L : ℕ, ∀ b : ℕ, 1 ≤ b → f b ≤ (D : ℝ)^(L*b) := by
  obtain ⟨c,hc,p⟩ := hf
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < D by
    exact_mod_cast (show 1 < D by omega))
  exact ⟨L,fun b hb => by rw [pow_mul]; exact (p b hb).2.trans (pow_le_pow_left₀ hc hL.le _)⟩

end Growth

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type) [∀ i, Fintype (B i)]

theorem weights (l R : ℕ) : Growth (fun b => (weight B (2^(l+b)) R b : ℝ)) := by
  simp only [weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  exact (((Growth.constant _ (by positivity)).mul (Growth.geometric _ (by positivity))).mul
    (Growth.constant _ (by positivity)) |>.mul (Growth.geometric _ (by positivity))).mul
      (Growth.geometric _ (by positivity))

theorem amplitude {D : ℕ} (hd : 2 ≤ D) (l k R n g H₀ : ℕ) :
    ∃ L : ℕ, ∀ b M : ℕ, 1 ≤ b → M ≤ H₀*b →
      let W := weight B (2^(l+b)) R b
      let H := k*(b+1)
      gain D H W n (upper M g n H) (cap D b W n g) ≤ (D : ℝ)^(L*b) := by
  let w := fun b => weight B (2^(l+b)) R b
  have hw : Growth (fun b => (w b : ℝ)) := weights B l R
  have base : Growth (fun b => (D : ℝ)^(k*(b+1))) := by
    simp only [pow_mul,pow_succ]
    exact (Growth.geometric _ (by positivity)).mul (Growth.constant _ (by positivity))
  have cp : Growth (fun b => cap D b (w b) n g) :=
    (Growth.geometric _ (by positivity)).mul
      ((hw.mul (Growth.constant _ (by positivity))).succ.pow _)
  have leading := (Growth.geometric ((D : ℝ)^H₀) (by positivity)).mul ((base.pow n).pow (g+1))
  obtain ⟨L,hL⟩ := ((leading.mul cp).mul
    (hw.mul ((Growth.constant (n : ℝ) (by positivity)).mul (base.pow n)))).rate hd
  refine ⟨L,fun b M hb hm => ?_⟩
  intro W H
  have high : (D : ℝ)^upper M g n H ≤
      ((D : ℝ)^H₀)^b * (((D : ℝ)^H)^n)^(g+1) := by
    rw [upper,← Nat.cast_mul,← Nat.cast_add,zpow_natCast,← pow_mul,← pow_mul,← pow_mul,
      ← pow_add]
    apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ D by omega))
    nlinarith only [hm]
  have cp₀ : 0 ≤ cap D b W n g := by unfold cap; positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right high cp₀)
    (by positivity)).trans (hL b hb)

#print axioms amplitude
end ATG.Shared
