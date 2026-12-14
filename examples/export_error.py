"""Print a Lean proof for the rank-one approximation of I₂ with two errors."""

from arithmetic_tensor_geometry import SharedIndex, SharedProduct, lean_error_certificate

target = SharedProduct([(0, 0), (1, 0)], [SharedIndex((0, 1), 2)])
print("import TwoSite")
print(lean_error_certificate(target, [[16, -256], [-1, 16]], [[0, 16], [0, 0]],
                             [0], b=4, q=4), end="")
print("""
namespace ATG.ExportedError
open ATG.Modular ATG.Dyadic ATG.ErrorSpectrum

noncomputable def e := Real.sqrt (((1:ℕ):ℝ)/(512:ℕ))

theorem admissible : 0 < theta e 4 4 := by
  have he : 0 ≤ e := Real.sqrt_nonneg _
  apply (theta_pos_iff he (by decide : 0 < 4)).mpr
  have small : e ≤ 1/16 := by
    unfold e
    apply Real.sqrt_le_iff.mpr
    norm_num
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (show 1+3*e ≤ 1+3*(1/16:ℝ) by linarith) (4+4)) (by norm_num)

theorem modular_example :
    theta e 4 4 * (logRank 1 2 - logRank 1 (scaled A 4).rank) ≤
      entropy (theta e 4 4) (alpha e) (beta 4 4) := by
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have h := (retained he (by decide) admissible 2).trans checked.2
  simpa only [one_mul] using log_rank_gap (by decide : 0 < 2) admissible
    (alpha_nonneg he) (show 0 ≤ beta 4 4 by unfold beta; positivity)
    (by unfold theta; ring) (by norm_num : (0:ℝ) ≤ 1) h

#print axioms modular_example
end ATG.ExportedError
""")
