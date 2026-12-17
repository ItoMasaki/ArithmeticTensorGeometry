import PrecisionRateSlots
import PrecisionBatchShared
import PrecisionBatchSlots
import PrecisionRebatchRel

/-! Compress an arbitrary modular comparison into a normalized menu
without selector bits. A single delimiter distinguishes the number
of full-support slots devoted to branch and selector information. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Batching Finset Filter

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {S : I → Finset ι} {w : I → ℝ} {δ : ℝ} {h d : I}
    {x y t : I → ℕ} {k r : ℕ}

/-- Any capacities meeting a uniform lower threshold work. The cost
of the distinguished full support is the selector price. -/
theorem rebatch_log (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (full : S h = univ) (hh : w h = δ) (hd : d ≠ h)
    (rel : target S t ≤ supply S x k) (hr : 0 < r)
    (hy : ∀ i, (r:ℝ)*(sumPrice w x δ + (k:ℝ)*δ) + 1 ≤ (y i:ℝ)*w i) :
    target S (fun i => t i * r) ≤ supply S y 0 := by
  refine rebatch_rel hr rel (unbatch_words S t r) ?_
  filter_upwards [rate_slots w x y k r hw hp h hh hy] with n slots
  choose u q fit room cover using slots
  obtain ⟨f,eq,enough⟩ := marked_slots h d hd u q fit
  let b (a : Tag I k (n*r)) := q a * y h
  obtain ⟨tag,sep⟩ := kraft_tags w x k (n*r) hp b cover
  have same (a a') (e : f a = f a') : b a = b a' := by unfold b; rw [eq a a' e]
  refine reindex_shared S full f b tag same (fun a a' e => sep a a' (same a a' e)) ?_
  intro a p
  apply le_trans _ (Nat.mul_le_mul_right (y p) (enough a p))
  rw [add_mul]
  refine Nat.add_le_add (room a p) ?_
  by_cases e : p = h
  · simp [e,b]
  · simp [e]

theorem rebatch_normalized (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (full : S h = univ) (hh : w h = δ) (hd : d ≠ h)
    (rel : target S t ≤ supply S x k) (hr : 0 < r)
    {B : ℝ} (room : (r:ℝ)*(sumPrice w x δ + (k:ℝ)*δ) + (1 + ∑ i, w i) ≤ B) :
    target S (fun i => t i * r) ≤ supply S (budgetCaps w B) 0 := by
  apply rebatch_log hw hp full hh hd rel hr
  intro i
  have floor := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (B / w i)).le (hw i).le
  rw [div_mul_cancel₀ _ (hw i).ne',add_mul,one_mul] at floor
  have wi := single_le_sum (s := univ) (f := w) (fun j _ => (hw j).le) (mem_univ i)
  unfold budgetCaps
  linarith only [wi,floor,room]

#print axioms rebatch_log
#print axioms rebatch_normalized
end ATG.Precision
