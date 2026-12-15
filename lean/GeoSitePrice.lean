import GeoSiteBits

/-! A cut with a singleton side can be priced by a slice in that
direction. The direction is chosen separately for each branch word,
but the mixed-error lower bound is applied once to the whole map. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Slices Finset Real
open scoped Classical

variable {ι I A J : Type} [Fintype A]

/-- Clearing a direction-dependent denominator costs exactly the bits
missed by this cut. Only the logarithmic height loss needs a uniform bound. -/
private theorem site_weight (T : A → Finset ι) (t : A → ℕ) (i : ι) (m h : ℕ) :
    ((2:ℝ)^(∑ a, t a))^m * mixedWeight (siteDim T (fun a => 2^t a) i ^ m) h ≤
      (↑(2*h + (∑ a, t a)*m + 1 : ℕ) : ℝ) * ((2:ℝ)^Cuts.missing {i} T t)^m := by
  let D := siteDim T (fun a => 2^t a) i ^ m
  have pos : 0 < D := pow_pos (siteDim_pos T (fun a => 2^t a) (fun a => by positivity) i) m
  have bits : Nat.clog 2 D ≤ (∑ a, t a)*m :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (site_pow_le T t m i)
  have split : ((2:ℝ)^(∑ a, t a))^m = (D : ℝ) * ((2:ℝ)^Cuts.missing {i} T t)^m := by
    unfold D
    exact_mod_cast (show (2^(∑ a, t a))^m =
      siteDim T (fun a => 2^t a) i ^ m * (2^Cuts.missing {i} T t)^m by
        rw [← mul_pow,site_mul_missing])
  rw [split,mul_right_comm,mixedWeight,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (add_le_add (add_le_add le_rfl bits) le_rfl)) (by positivity)

namespace Cuts
variable [Fintype ι] {P : Cuts ι}

/-- Every positive cut agrees with a singleton on all supports. Either
orientation is allowed, and the same point may represent several cuts. -/
def SingletonCuts (P : Cuts ι) : Prop :=
  ∀ L, 0 < P.w L → ∃ i, ∀ s, Cross {i} s ↔ Cross L s

variable [DecidableEq ι] [Nonempty ι] [Fintype I] [DecidableEq A] [Fintype J]
    {S : I → Finset ι} {T : A → Finset ι} {t : A → ℕ} {x : I → ℕ}
    {m n K b k q : ℕ}

private theorem site_word_lower (single : P.SingletonCuts)
    (L : (Fin n → I) → Finset ι) (pos : ∀ w, 0 < P.w (L w))
    (f : Maps (Axis (target T t).axis m) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f)
    (size : ∀ i, Fintype.card (Axis (supply S x k).axis n i) ≤ 2^b)
    (acc : Accuracy q (power (target T t).entries m) (run f (power (supply S x k).entries n)))
    (tiny : (∏ i, siteDim T (fun a => 2^t a) i ^ m) < 2^q) :
    ((2:ℝ)^(∑ a, t a))^m ≤ (↑(2*(K+b) + (∑ a, t a)*m + 1 : ℕ) : ℝ) *
      ((Fintype.card J : ℝ) * ∑ w : Fin n → I, ((2:ℝ)^missing (L w) T t)^m *
        ∏ j, ((2:ℝ)^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0))) := by
  choose p same using fun w => single (L w) (pos w)
  have proper (w) := (same w univ).mpr (P.full_cross (pos w) rfl)
  have lower := mixed_word_lower S x k n T (fun a => 2^t a) (fun _ => by positivity)
    m p proper f (fun _ => b) bound size acc tiny
  refine le_trans (le_mul_of_one_le_right (by positivity) lower) ?_
  rw [mul_left_comm _ (Fintype.card J : ℝ),mul_left_comm (↑(_ : ℕ) : ℝ) (Fintype.card J : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  have weight := site_weight T t (p w) m (K+b)
  simp only [missing,same w] at weight
  simp only [missing,same w,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right weight (by positivity)

/-- Finite mixed-error bound. The two tensor powers, label families
and bit budgets can be independent. -/
theorem site_finite_price [Nonempty I] (single : P.SingletonCuts) (hp : 0 < width P.w univ)
    (f : Maps (Axis (target T t).axis m) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f)
    (size : ∀ i, Fintype.card (Axis (supply S x k).axis n i) ≤ 2^b)
    (acc : Accuracy q (power (target T t).entries m) (run f (power (supply S x k).entries n)))
    (tiny : (∏ i, siteDim T (fun a => 2^t a) i ^ m) < 2^q) :
    ((2:ℝ)^((∑ a, (t a : ℝ) * width P.w (T a)) / width P.w univ))^m ≤
      (↑(2*(K+b) + (∑ a, t a)*m + 1 : ℕ) : ℝ) * ((Fintype.card J : ℝ) *
        ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n) := by
  obtain ⟨L,pos,cost⟩ := P.word_cost hp T S t x k m n
  have lower := site_word_lower single L pos f bound size acc tiny
  let loss := (∑ a, (t a : ℝ)) - (∑ a, (t a : ℝ) * width P.w (T a)) / width P.w univ
  apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^loss)^m by positivity)
  rw [← mul_pow,← rpow_add (by norm_num : (0:ℝ) < 2),sub_add_cancel,
    ← Nat.cast_sum,rpow_natCast,mul_left_comm _ (↑(_ : ℕ) : ℝ),
    mul_left_comm _ (↑(Fintype.card J) : ℝ)]
  exact lower.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)) (by positivity))

#print axioms site_finite_price
end Cuts
end ATG.Geo
