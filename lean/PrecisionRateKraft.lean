import PrecisionBudget
import PrecisionBatchView

/-! Counting words above a score threshold. The total exponential mass
is the power of the one-letter mass, so a high payload cost leaves
correspondingly fewer possible branch words. -/
noncomputable section
namespace ATG.Precision
open Finset Real
open scoped Classical

variable {I : Type} [Fintype I] [Nonempty I]

theorem kraft_mass (w : I → ℝ) (x : I → ℕ) {δ : ℝ} (hp : 0 < δ) (r : ℕ) :
    (∑ p : Fin r → I, (2:ℝ)^((∑ j, (x (p j) : ℝ) * w (p j)) / δ)) =
      (2:ℝ)^((r:ℝ) * sumPrice w x δ / δ) := by
  have h2 : 0 < (2:ℝ) := by norm_num
  let f (i : I) := (2:ℝ)^((x i : ℝ) * w i / δ)
  let M := ∑ i, f i
  have pos : 0 < M := sum_pos (fun i _ => rpow_pos_of_pos h2 _) univ_nonempty
  have one : (2:ℝ)^(sumPrice w x δ / δ) = M := by
    rw [sumPrice,if_neg hp.ne',mul_div_cancel_left₀ _ hp.ne']
    change (2:ℝ)^(log M / log 2) = M
    rw [rpow_def_of_pos h2, mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
      exp_log pos]
  conv_rhs =>
    rw [mul_div_assoc,mul_comm (r:ℝ),rpow_mul_natCast h2.le,one,
      ← Fintype.card_fin r,← card_univ,← prod_const]
  unfold M
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [div_eq_mul_inv,sum_mul,rpow_sum_of_pos h2]
  simp only [f,div_eq_mul_inv]

/-- Any family encoded by distinct words above the given threshold
fits in the same real-valued counting bound. -/
theorem kraft_count_of_injective (w : I → ℝ) (x : I → ℕ) {δ : ℝ} (hp : 0 < δ)
    {r : ℕ} (a : ℝ) {A : Type} [Fintype A] (p : A → Fin r → I)
    (inj : Function.Injective p)
    (bound : ∀ i, a ≤ ∑ j, (x (p i j) : ℝ) * w (p i j)) :
    (Fintype.card A : ℝ) ≤ (2:ℝ)^(((r:ℝ) * sumPrice w x δ - a) / δ) := by
  have h2 : 0 < (2:ℝ) := by norm_num
  let f (u : Fin r → I) := (2:ℝ)^((∑ j, (x (u j) : ℝ) * w (u j)) / δ)
  rw [sub_div,rpow_sub h2,le_div_iff₀ (rpow_pos_of_pos h2 _),← kraft_mass w x hp r]
  calc
    _ = ∑ _ : A, (2:ℝ)^(a/δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ i : A, f (p i) := sum_le_sum fun i _ =>
      rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (bound i) hp.le)
    _ = ∑ u ∈ univ.image p, f u := (sum_image inj.injOn).symm
    _ ≤ ∑ u, f u := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (rpow_pos_of_pos h2 _).le)

theorem kraft_count (w : I → ℝ) (x : I → ℕ) {δ : ℝ} (hp : 0 < δ) (r : ℕ) (a : ℝ) :
    (Fintype.card {p : Fin r → I // a ≤ ∑ j, (x (p j) : ℝ) * w (p j)} : ℝ) ≤
      (2:ℝ)^(((r:ℝ) * sumPrice w x δ - a) / δ) :=
  kraft_count_of_injective w x hp a (r := r) Subtype.val Subtype.val_injective
    (fun i => i.property)

#print axioms kraft_mass
#print axioms kraft_count_of_injective
#print axioms kraft_count

namespace Batching

private theorem tag_price (w : I → ℝ) (x : I → ℕ) (k : ℕ) {δ : ℝ} (hp : 0 < δ) :
    sumPrice (fun i : Fin (2^k) × I => w i.2) (fun i => x i.2) δ =
      sumPrice w x δ + (k:ℝ)*δ := by
  have pos : 0 < ∑ i, (2:ℝ)^((x i : ℝ) * w i / δ) :=
    sum_pos (fun i _ => by positivity) univ_nonempty
  rw [sumPrice,sumPrice,if_neg hp.ne',if_neg hp.ne',Fintype.sum_prod_type]
  dsimp only
  rw [
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by positivity) pos.ne',log_pow,add_div,
    mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

variable [DecidableEq I]

omit [Nonempty I] in
theorem fiber_score (w : I → ℝ) (x : I → ℕ) {k n : ℕ} (a : Tag I k n) :
    (∑ j, (x (a j).2 : ℝ) * w (a j).2) =
      ∑ p, (Fintype.card (Fiber a p) : ℝ) * (x p : ℝ) * w p := by
  rw [← Fintype.sum_fiberwise (fun j => (a j).2) (fun j => (x (a j).2 : ℝ) * w (a j).2)]
  refine sum_congr rfl fun p _ => ?_
  calc
    _ = ∑ _ : Fiber a p, (x p : ℝ) * w p := sum_congr rfl fun i _ => by rw [i.property]
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

/-- Encode the original branch and selector words by length classes.
The new length may be smaller when the old payload costs more.
Only tags of the same new length must be distinguished here. -/
theorem kraft_tags (w : I → ℝ) (x : I → ℕ) (k n : ℕ) {δ : ℝ} (hp : 0 < δ)
    (b : Tag I k n → ℕ)
    (hb : ∀ a, (n:ℝ) * (sumPrice w x δ + (k:ℝ)*δ) ≤
      (∑ p, (Fintype.card (Fiber a p) : ℝ) * (x p : ℝ) * w p) + (b a : ℝ)*δ) :
    ∃ tag : ∀ a, Fin (2^b a), ∀ a a', b a = b a' → (tag a).val = (tag a').val → a = a' := by
  let P := sumPrice w x δ + (k:ℝ)*δ
  have room (d : ℕ) : Nonempty ({a // b a = d} ↪ Fin (2^d)) := by
    let f (a : {a // b a = d}) := a.val
    have bound (a : {a // b a = d}) :
        (n:ℝ)*P - (d:ℝ)*δ ≤ ∑ j, (x (f a j).2 : ℝ) * w (f a j).2 := by
      rw [fiber_score w x (f a),sub_le_iff_le_add]
      exact (a.property ▸ hb a.val)
    have count := kraft_count_of_injective (fun i : Fin (2^k) × I => w i.2)
      (fun i => x i.2) hp _ f Subtype.val_injective bound
    rw [tag_price w x k hp,show (n:ℝ)*(sumPrice w x δ + (k:ℝ)*δ) -
      ((n:ℝ)*P - (d:ℝ)*δ) = (d:ℝ)*δ from sub_sub_cancel _ _,
      mul_div_cancel_right₀ _ hp.ne',rpow_natCast] at count
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact_mod_cast count
  let enc (d) := Classical.choice (room d)
  let tag (a) := enc (b a) ⟨a,rfl⟩
  have val (d a) (h : b a = d) : (tag a).val = (enc d ⟨a,h⟩).val := by
    subst d
    rfl
  refine ⟨tag,fun a a' h eq => ?_⟩
  rw [val _ _ h] at eq
  exact congrArg Subtype.val ((enc (b a')).injective (Fin.ext eq))

#print axioms fiber_score
#print axioms kraft_tags
end Batching
end ATG.Precision
