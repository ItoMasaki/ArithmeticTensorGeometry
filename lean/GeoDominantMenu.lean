import GeoSelectorTag
import GeoTypes

/-! Extract a shared product from a powered supply. Classify the
branches with the selector set to zero, then restore every selector
word in the shared tag. The degree of the loss is the number of
branches, independent of the number of selector bits. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.ModOrder ATG.Precision Finset Real

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype A] [DecidableEq A] [Nonempty A]

theorem dominant_menu (P : Cuts ι) (hp : 0 < width P.w univ)
    (T : A → Finset ι) (t : A → ℕ) (j n : ℕ) :
    ∃ (w : Fin n → A) (d : ℕ) (pick : ∀ i, (target (menu T w) (loads t w d)).axis i →
        Axis (supply T t j).axis n i),
      (∀ u, power (supply T t j).entries n (fun i => pick i (u i)) =
        (target (menu T w) (loads t w d)).entries u) ∧
      (∑ i, loads t w d i) ≤ (j + Fintype.card A + ∑ a, t a)*n ∧
      ((2:ℝ)^(P.quoteSupply T t j / width P.w univ))^n ≤
        (↑(2*(n+1)^Fintype.card A : ℕ) : ℝ) *
          (2:ℝ)^((∑ i, (loads t w d i : ℝ) * width P.w (menu T w i)) / width P.w univ) := by
  obtain ⟨w,d,e,perm,dom⟩ := P.dominant hp T t 0 n
  simp only [Fintype.card_prod,Fintype.card_fin,pow_zero,one_mul] at dom
  obtain ⟨E,perm',limit⟩ := selector_tag j t w e perm
  obtain ⟨pick,sel⟩ := extract T t w E perm'
  refine ⟨w,j*n+d,pick,sel,limit,?_⟩
  have h2 : (0:ℝ) < 2 := by norm_num
  have split : (2:ℝ)^(P.quoteSupply T t j / width P.w univ) =
      (2:ℝ)^j * 2^(P.quoteSupply T t 0 / width P.w univ) := by
    rw [quoteSupply,quoteSupply,Nat.cast_zero,zero_mul,add_zero,add_div,
      mul_div_cancel_right₀ _ hp.ne',add_comm,rpow_add h2,rpow_natCast]
  rw [split,mul_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_left dom (by positivity)).trans_eq ?_
  rw [mul_left_comm,← rpow_natCast,← rpow_add h2,Fintype.sum_option,add_div]
  change _ = _ * (2:ℝ)^((↑(j*n+d) : ℝ) * width P.w univ / width P.w univ +
    (∑ i, (t (w i) : ℝ) * width P.w (T (w i))) / width P.w univ)
  rw [mul_div_cancel_right₀ _ hp.ne',Nat.cast_add,add_assoc]

#print axioms dominant_menu
end ATG.Geo.Cuts
