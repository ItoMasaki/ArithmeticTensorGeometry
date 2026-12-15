import GeoTarget

/-! Line realizations of prescribed widths. The total range of the
realization may be strictly smaller than the prescribed selector scale. -/
namespace ATG.Geo
open ATG.Precision Finset Real

variable {I : Type} [Fintype I] [Nonempty I]

/-- At fixed branch values, increasing the positive scale increases
the log-sum-exp price. The branch widths need not be nonnegative. -/
theorem sumPrice_mono_scale (W : I → ℝ) (x : I → ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    sumPrice W x a ≤ sumPrice W x b := by
  have hb := ha.trans_le hab
  let f := fun (r : ℝ) (i : I) => (2:ℝ)^((x i:ℝ) * W i / r)
  let Z := fun r => ∑ i, f r i
  have pos (r i) : 0 < f r i := rpow_pos_of_pos (by norm_num) _
  have total (r) : 0 < Z r := sum_pos (fun i _ => pos r i) univ_nonempty
  have bound : Z a ≤ (Z b)^(b/a) := by
    apply (div_le_one (rpow_pos_of_pos (total b) (b/a))).mp
    calc
      Z a / (Z b)^(b/a) = ∑ i, (f b i / Z b)^(b/a) := by
        unfold Z
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [div_rpow (pos b i).le (total b).le]
        congr 1
        unfold f
        rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        field_simp
      _ ≤ ∑ i, f b i / Z b := by
        refine sum_le_sum fun i hi => rpow_le_self_of_le_one
          (div_nonneg (pos b i).le (total b).le) ((div_le_one (total b)).mpr ?_)
          ((one_le_div ha).mpr hab)
        exact single_le_sum (f := f b) (fun j _ => (pos b j).le) hi
      _ = 1 := by rw [← sum_div]; exact div_self (total b).ne'
  have h := log_le_log (total a) bound
  rw [log_rpow (total b)] at h
  rw [sumPrice,sumPrice,if_neg ha.ne',if_neg hb.ne']
  change a * (log (Z a) / log 2) ≤ b * (log (Z b) / log 2)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (by rw [← mul_assoc,mul_div_cancel₀ _ ha.ne'])

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq I]

/-- Only the widths on the given supports have to be realized as ranges.
The cuts themselves need not be threshold cuts. -/
theorem target_of_ranges (P : Cuts ι) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (hp : 0 < width P.w univ) (z : ι → ℝ)
    (same : ∀ i, width (line z).w (S i) = width P.w (S i))
    (le : width (line z).w univ ≤ width P.w univ) : P.TargetTest S := by
  intro t x k rel
  rcases (width_nonneg _ (line z).nn univ).eq_or_lt with zero|pos
  · have vanishes (i : I) : width P.w (S i) = 0 := by
      rw [← same i]
      exact le_antisymm ((width_mono _ (line z).nn (subset_univ (S i))).trans_eq zero.symm)
        (width_nonneg _ (line z).nn _)
    simpa only [vanishes,mul_zero,sum_const_zero] using
      (Cuts.quote_nonneg (S := S) hp x k)
  · have h := line_target z S hs pos t x k rel
    simp only [Cuts.quoteSupply,same] at h
    exact h.trans (add_le_add (sumPrice_mono_scale _ _ pos le)
      (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)))

#print axioms sumPrice_mono_scale
#print axioms target_of_ranges
end ATG.Geo
