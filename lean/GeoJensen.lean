import GeoWeighted

/-! Averaging cut evaluations pays the average log branch count.
The corresponding log sum at the averaged label widths can be smaller. -/
namespace ATG.Geo.Cuts
open ATG.Precision Finset Real
open scoped Classical

private theorem exp_avg {J : Type} [Fintype J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (f : J → ℝ) (t : ℝ) (ht : (∑ j, w j) * t = ∑ j, w j * f j) :
    (∑ j, w j) * exp t ≤ ∑ j, w j * exp (f j) := by
  calc
    _ = ∑ j, w j * ((f j - t + 1) * exp t) := by
      simp only [← mul_assoc, mul_add, mul_sub, mul_one]
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← sum_mul,ht,sub_self,zero_add]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
      exact (mul_le_mul_of_nonneg_right (add_one_le_exp (f j - t)) (exp_pos t).le).trans_eq
        (by rw [← exp_add,sub_add_cancel])

variable {ι I : Type} [Fintype ι] [Fintype I] [Nonempty I]

theorem branch_lower (P : Cuts ι) (S : I → Finset ι) (x : I → ℕ)
    (hp : 0 < width P.w univ) :
    sumPrice (fun i => width P.w (S i)) x (width P.w univ) ≤
      ∑ L, P.w L * bits (branches L S x) := by
  let d := width P.w univ
  let B := fun L => (branches L S x : ℝ)
  let b := (∑ L, P.w L * log (B L)) / d
  have pos : 0 < d := hp
  have bpos (L) : 0 < B L := by
    unfold B branches
    exact_mod_cast sum_pos (fun i _ => pow_pos (by decide : (0 : ℕ) < 2) _) univ_nonempty
  let y (i : I) := (2:ℝ) ^ ((x i : ℝ) * width P.w (S i) / d)
  let v (i : I) (L : Finset ι) := if Cross L (S i) then x i else 0
  have pay (i : I) : d * (y i / exp b) ≤ ∑ L, P.w L * ((2:ℝ)^(v i L) / B L) := by
    let f (L : Finset ι) := (v i L : ℝ) * log 2 - log (B L)
    let t := log 2 * ((x i : ℝ) * width P.w (S i) / d) - b
    have ht : (∑ L, P.w L) * t = ∑ L, P.w L * f L := by
      rw [← P.total]
      change d * (_ - b) = _
      simp only [f,mul_sub,sum_sub_distrib]
      congr 1
      · calc
          _ = width P.w (S i) * ((x i : ℝ) * log 2) := by field_simp; ring
          _ = _ := by
            rw [width,sum_mul]
            refine sum_congr rfl fun L _ => ?_
            by_cases cross : Cross L (S i) <;> simp [v,cross]
      · exact mul_div_cancel₀ _ pos.ne'
    have hf (L) : exp (f L) = (2:ℝ)^(v i L) / B L := by
      unfold f
      rw [exp_sub,exp_nat_mul,exp_log (by norm_num),exp_log (bpos L)]
    have le := exp_avg P.nn f t ht
    simp only [hf,← P.total] at le
    unfold t at le
    rwa [exp_sub,← rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at le
  have total : (∑ i, y i) ≤ exp b := by
    have le := sum_le_sum (s := univ) fun i _ => pay i
    rw [← mul_sum,← sum_div,sum_comm] at le
    have norm (L : Finset ι) : (∑ i, P.w L * ((2:ℝ)^(v i L) / B L)) = P.w L := by
      have hb : (∑ i, (2:ℝ)^(v i L)) = B L := by simp [B,branches,v]
      rw [← mul_sum,← sum_div,hb,div_self (bpos L).ne',mul_one]
    simp only [norm,← P.total] at le
    exact (div_le_one (exp_pos b)).mp (le_of_mul_le_mul_left (le.trans_eq (mul_one d).symm) pos)
  have sy : 0 < ∑ i, y i :=
    sum_pos (fun i _ => rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _) univ_nonempty
  rw [sumPrice, if_neg hp.ne']
  change d * (log (∑ i, y i) / log 2) ≤ _
  have cost := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp sy).mpr total) pos.le
  rw [show d*b = ∑ L, P.w L * log (B L) from mul_div_cancel₀ _ pos.ne'] at cost
  simpa only [bits,B,mul_div_assoc, sum_div] using
    div_le_div_of_nonneg_right cost (log_pos (by norm_num : (1:ℝ) < 2)).le

#print axioms branch_lower
end ATG.Geo.Cuts
