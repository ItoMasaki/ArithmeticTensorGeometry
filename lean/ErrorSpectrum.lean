import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Conditional scalar consequences of the modular hyperedge inequality.
No postulate about the existence or properties of the flat is introduced. -/
noncomputable section
namespace ATG.ErrorSpectrum
open Real

def entropy (t a b : ℝ) := -(t*log t + a*log a + b*log b) / log 2

private theorem term (x : ℝ) (hx : 0 ≤ x) :
    -(x * log x) ≤ x * log 3 + 1/3 - x := by
  rcases hx.eq_or_lt with h|h
  · subst x; norm_num
  have hl := log_le_sub_one_of_pos (show (0:ℝ) < (3*x)⁻¹ by positivity)
  rw [log_inv, log_mul (by norm_num) h.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub, show x * (3*x)⁻¹ = 1/3 by field_simp; ring] at hh
  linarith

theorem entropy_cap {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (mass : t+a+b = 1) : entropy t a b ≤ log 3 / log 2 := by
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith [term t ht, term a ha, term b hb, congrArg (· * log 3) mass]

def lower (w t a b χ Δ h : ℝ) := w - ((a+b)*χ + Δ*h)/t

theorem spectral {w P t a b KL KG χ Δ : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (mass : t+a+b = 1) (hd : 0 ≤ Δ)
    (hl : KL ≤ χ) (hg : KG ≤ χ)
    (modular : t*(w-P) ≤ a*KL + b*KG + Δ*entropy t a b) :
    lower w t a b χ Δ (log 3 / log 2) ≤ lower w t a b χ Δ (entropy t a b) ∧
    lower w t a b χ Δ (entropy t a b) ≤ P := by
  unfold lower
  constructor
  · exact sub_le_sub_left (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (entropy_cap ht.le ha hb mass) hd)) ht.le) _
  · rw [sub_le_comm, le_div_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hg hb]

theorem wire {L P W Δ : ℝ} {m : ℕ} (hw : 0 ≤ W) (h : L ≤ P)
    (budget : P ≤ W + Δ*(log m / log 2)) :
    max 0 (L - Δ*(log m / log 2)) ≤ W := max_le hw (by linarith)

#print axioms spectral
#print axioms wire
end ATG.ErrorSpectrum
