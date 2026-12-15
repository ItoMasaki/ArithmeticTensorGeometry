import GeoExtension
import GeoExtreme

/-! Choose one cut per branch word before summing the costs. Averaging
the number of bits of a single word avoids averaging logarithms of sums. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.Precision Finset Real
open scoped Classical

variable {ι I : Type} [Fintype ι] [Fintype I]

/-- Bits that must be carried separately when the endpoints of a
target label lie on the same side of the chosen cut. -/
def missing (L : Finset ι) (S : I → Finset ι) (t : I → ℕ) : ℕ :=
  ∑ i, if Cross L (S i) then 0 else t i

private theorem mean_missing (P : Cuts ι) (S : I → Finset ι) (t : I → ℕ) :
    ∑ L, P.w L * (missing L S t : ℝ) =
      width P.w univ * ∑ i, (t i : ℝ) - ∑ i, (t i : ℝ) * width P.w (S i) := by
  simp only [missing,Nat.cast_sum,mul_sum]
  rw [sum_comm,← sum_sub_distrib,P.total]
  refine sum_congr rfl fun i _ => ?_
  rw [width,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : Cross L (S i) <;> simp [h,mul_comm]

private theorem below_mean (P : Cuts ι) (hp : 0 < width P.w univ)
    (f : Finset ι → ℝ) (g : ℝ) (avg : ∑ L, P.w L * f L = width P.w univ * g) :
    ∃ L, 0 < P.w L ∧ f L ≤ g := by
  obtain ⟨L,hL,_⟩ := P.positive_cut hp
  rw [P.total,sum_mul] at avg
  by_contra! bad
  apply (ne_of_gt _) avg
  refine sum_lt_sum (fun M _ => ?_)
    ⟨L,mem_univ _,mul_lt_mul_of_pos_left (bad L hL) hL⟩
  rcases (P.nn M).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  · exact (mul_lt_mul_of_pos_left (bad M h) h).le

variable [Nonempty I]

/-- The target may have a different family of labels and a different
power from the supply. Each word uses a cut whose bit count is at most the mean. -/
theorem word_cost {A : Type} [Fintype A] (P : Cuts ι) (hp : 0 < width P.w univ)
    (U : A → Finset ι) (S : I → Finset ι) (t : A → ℕ) (x : I → ℕ) (k m n : ℕ) :
    ∃ L : (Fin n → I) → Finset ι, (∀ w, 0 < P.w (L w)) ∧
      (∑ w : Fin n → I, ((2:ℝ)^(missing (L w) U t))^m *
        ∏ j, ((2:ℝ)^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0))) ≤
      ((2:ℝ)^((∑ i, (t i : ℝ)) - (∑ i, (t i : ℝ) * width P.w (U i)) / width P.w univ))^m *
        ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n := by
  let d := width P.w univ
  let T := ∑ i, (t i : ℝ) * width P.w (U i)
  let B := (∑ i, (t i : ℝ)) - T / d
  let a (i : I) := (x i : ℝ) * width P.w (S i) / d
  let g (i : I) := (k : ℝ) + a i
  let f (L : Finset ι) (i : I) : ℝ :=
    (k : ℝ) + ((if Cross L (S i) then x i else 0 : ℕ) : ℝ)
  have hd : 0 < d := hp
  have h2 : (0:ℝ) < 2 := by norm_num
  have avg (i) : ∑ L, P.w L * f L i = width P.w univ * g i := by
    have cross : ∑ L, P.w L * ((if Cross L (S i) then x i else 0 : ℕ) : ℝ) =
        (x i : ℝ) * width P.w (S i) := by
      rw [width,mul_sum]
      refine sum_congr rfl fun L _ => ?_
      by_cases h : Cross L (S i) <;> simp [h,mul_comm]
    simp only [f,mul_add,sum_add_distrib]
    rw [cross,← sum_mul,← P.total]
    change d * _ + _ = d * ((k : ℝ) + a i)
    unfold a
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
  have cut (w : Fin n → I) : ∃ L, 0 < P.w L ∧
      (missing L U t : ℝ) * m + ∑ j, f L (w j) ≤ B * m + ∑ j, g (w j) := by
    apply below_mean P hp
    simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,mean_missing]
    congr 1
    · change (d * _ - T) * _ = d * B * _
      unfold B
      rw [mul_sub,mul_div_cancel₀ _ hd.ne']
    · simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => avg (w j)
  choose L pos le using cut
  refine ⟨L,pos,?_⟩
  have total : (∑ i, (2:ℝ) ^ g i) = (2:ℝ)^(P.quoteSupply S x k / d) := by
    let H := ∑ i, (2:ℝ) ^ a i
    have hH : 0 < H := sum_pos (fun i _ => rpow_pos_of_pos h2 _) univ_nonempty
    have logH : (2:ℝ) ^ (log H / log 2) = H := by
      rw [rpow_def_of_pos h2, mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne',
        exp_log hH]
    have he : P.quoteSupply S x k / d = (k:ℝ) + log H / log 2 := by
      rw [quoteSupply,sumPrice,if_neg hp.ne']
      change (d * (log H / log 2) + (k:ℝ) * d) / d = _
      rw [add_div,mul_div_cancel_right₀ _ hd.ne',mul_div_cancel_left₀ _ hd.ne',add_comm]
    rw [he,rpow_add h2,logH]
    simp only [g,rpow_add h2,← mul_sum,H]
  conv_rhs =>
    arg 2
    rw [← total,← Fintype.card_fin n,← card_univ,← prod_const,Fintype.prod_sum]
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (le w)
  rw [rpow_add h2,rpow_add h2,rpow_mul_natCast h2.le,rpow_mul_natCast h2.le,
    rpow_sum_of_pos h2,rpow_sum_of_pos h2] at h
  simpa only [f,rpow_add h2,rpow_natCast] using h

#print axioms word_cost
end ATG.Geo.Cuts
