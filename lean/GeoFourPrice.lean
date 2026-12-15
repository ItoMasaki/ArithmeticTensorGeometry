import GeoFourLoss
import GeoFourWords
import GeoFourChoice

/-! Apply the normalized lower bound once, after summing all words.
Replacing a word's cut is allowed when it increases neither its missing
target bits nor its supply bits. The price uses the original weights. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.ModOrder ATG.Precision ATG.Partition Finset Real
open scoped Classical

variable {A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]
    {P : Cuts (Fin 4)} {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k m n K b q d : ℕ}

private theorem four_word_lower (L : Finset (Fin 4)) (two : L.card = 2)
    (N : (Fin n → I) → Finset (Fin 4)) (mem : ∀ w, N w ∈ cuts)
    (ok : ∀ w, N w = L ∨ ∃ i, N w = {i})
    (f : Maps (Axis (target T t).axis m) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f) (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^b)
    (acc : Accuracy q (power (target T t).entries m) (run f (power (supply S x k).entries n)))
    (bits : 4*((∑ a, t a)*m) ≤ d) (tiny : d+d < q) :
    ((2:ℝ)^(∑ a, t a))^m ≤ (fourLoss (4*K+b) d : ℝ) *
      ((Fintype.card J : ℝ) * ∑ w : Fin n → I, ((2:ℝ)^missing (N w) T t)^m *
        ∏ j, ((2:ℝ)^k * 2^(if Cross (N w) (S (w j)) then x (w j) else 0))) := by
  obtain ⟨D,_,C,dec,range,count⟩ := supply_weighted S x k n N mem f bound size
  have dir (a : D) : C a = L ∨ ∃ i, C a = {i} := by
    obtain ⟨w,hw⟩ := range a
    rw [hw]
    exact ok w
  let c (M) := ((2:ℝ)^missing M T t)^m
  have eq (M : Finset (Fin 4)) (r : ℕ) :
      ((2:ℝ)^(∑ a, t a))^m * ((↑(r * fourLoss (4*K+b) d) : ℝ) / ((2:ℝ)^cutBits T t M)^m) =
        (fourLoss (4*K+b) d : ℝ) * (r * c M) := by
    have split : (∑ a, t a) = missing M T t + cutBits T t M := by
      rw [missing,cutBits,← sum_add_distrib]
      exact sum_congr rfl fun a _ => by by_cases e : Cross M (T a) <;> simp [e]
    rw [split,pow_add,mul_pow,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    unfold c
    ring
  have lo := four_weighted_lower T t L dir dec acc bits tiny
  refine le_trans (le_mul_of_one_le_right (by positivity) lo) (le_of_eq ?_)
  rw [mul_add,mul_sum]
  simp_rw [eq]
  rw [← mul_sum,← mul_add,split_weight C L two dir c,count]
  simp only [c,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

variable [Nonempty I]

theorem four_finite_price (choice : P.FourChoice T t S x) (hp : 0 < width P.w univ)
    (f : Maps (Axis (target T t).axis m) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f) (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^b)
    (acc : Accuracy q (power (target T t).entries m) (run f (power (supply S x k).entries n)))
    (bits : 4*((∑ a, t a)*m) ≤ d) (tiny : d+d < q) :
    ((2:ℝ)^((∑ a, (t a : ℝ) * width P.w (T a)) / width P.w univ))^m ≤
      (fourLoss (4*K+b) d : ℝ) * ((Fintype.card J : ℝ) *
        ((2:ℝ)^(P.quoteSupply S x k / width P.w univ))^n) := by
  obtain ⟨L,two,replace⟩ := choice
  obtain ⟨M,pos,cost⟩ := P.word_cost hp T S t x k m n
  choose N mem ok fewer cheaper using fun w => replace (M w) (pos w)
  have lower := four_word_lower L two N mem ok f bound size acc bits tiny
  let loss := (∑ a, (t a : ℝ)) - (∑ a, (t a : ℝ) * width P.w (T a)) / width P.w univ
  apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^loss)^m by positivity)
  rw [← mul_pow,← rpow_add (by norm_num : (0:ℝ) < 2),sub_add_cancel,
    ← Nat.cast_sum,rpow_natCast,mul_left_comm _ (↑(fourLoss _ _) : ℝ),
    mul_left_comm _ (↑(Fintype.card J) : ℝ)]
  refine lower.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_trans ?_ cost) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  refine sum_le_sum fun w _ => mul_le_mul
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (fewer w)) _)
    (prod_le_prod (fun _ _ => by positivity) (fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (cheaper w (w j))) (by positivity)))
    (prod_nonneg fun _ _ => by positivity) (by positivity)

#print axioms four_finite_price
end ATG.Geo.Cuts
