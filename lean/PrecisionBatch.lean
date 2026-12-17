import PrecisionBatchSlots

/-! Amortize the branch names over the selector word. The original
positions carrying the same branch are packed together. One slot of
rounding loss per branch fits eventually because the packed capacity
allows one additional symbol per slot. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset Filter
open scoped Classical

variable {ι I : Type} [Fintype I] [DecidableEq I]

namespace Batching
variable {k n l r : ℕ}

private theorem schedule_size (a : Tag I k (n*r)) (large : Fintype.card I * (r+1) ≤ n) :
    (∑ p, (Fintype.card (Fiber a p) / (r+1) + 1)) ≤ n := by
  have total : (∑ p, Fintype.card (Fiber a p)) = n*r := by
    simpa [Fiber] using Fintype.sum_fiberwise (fun j => (a j).2) (fun _ => (1:ℕ))
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  rw [sum_mul]
  calc
    _ ≤ ∑ p, (Fintype.card (Fiber a p) + (r+1)) := by
      refine sum_le_sum fun p _ => ?_
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ = n*r + Fintype.card I * (r+1) := by
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,total]
    _ ≤ n*(r+1) := by rw [mul_add,mul_one]; exact Nat.add_le_add_left large _

private theorem assign [Nonempty I] (a : Tag I k (n*r))
    (large : Fintype.card I * (r+1) ≤ n) :
    ∃ b : Fin n → I, ∀ p, Fintype.card (Fiber a p) ≤
      (r+1) * Fintype.card {j // b j = p} := by
  let count (p : I) := Fintype.card (Fiber a p) / (r+1) + 1
  obtain ⟨b,slots⟩ := assign_slots count (schedule_size a large)
  refine ⟨b,fun p => ?_⟩
  exact (Nat.lt_mul_div_succ _ (Nat.succ_pos r)).le.trans
    (Nat.mul_le_mul_left _ (slots p))

omit [DecidableEq I] in
private theorem tags (n : ℕ) (hc : (2^k * Fintype.card I)^r ≤ 2^l) :
    Nonempty (Tag I k (n*r) ↪ (Fin n → Fin (2^l))) := by
  apply Function.Embedding.nonempty_of_card_le
  unfold Tag
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm n r,pow_mul]
  exact Nat.pow_le_pow_left hc n

end Batching

open Batching

/-- Local coordinate selections embed n·r ordinary supply positions into
n enlarged positions. The selector must fit all old selectors and tags.
No assumption on the supports or the original capacities is needed. -/
theorem supply_batch_code [DecidableEq ι] [Nonempty ι] [Nonempty I]
    (S : I → Finset ι) (x : I → ℕ) (k r l : ℕ) (_hr : 0 < r)
    (hc : (2^k * Fintype.card I)^r ≤ 2^l) :
    ∀ᶠ n : ℕ in atTop, ∃ e : ∀ i, Axis (supply S x k).axis (n*r) i →
      Axis (supply S (fun i => x i * (r+1)) l).axis n i,
      ∀ z, power (supply S x k).entries (n*r) z =
        power (supply S (fun i => x i * (r+1)) l).entries n (fun i => e i (z i)) := by
  filter_upwards [eventually_ge_atTop (Fintype.card I * (r+1))] with n large
  obtain ⟨sel⟩ := tags n hc
  choose b fit using fun a : Tag I k (n*r) => assign a large
  let f (a : Tag I k (n*r)) : Tag I l n := fun j => (sel a j, b a j)
  have inj : Function.Injective f := by
    intro u v h
    exact sel.injective (funext fun j => congrArg Prod.fst (congrFun h j))
  have enough (a : Tag I k (n*r)) (p : I) :
      Nonempty (ArrayAt x a p ↪ ArrayAt (fun i => x i * (r+1)) (f a) p) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold ArrayAt
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (fit a p))
  exact Batching.reindex S f inj (fun a p => Classical.choice (enough a p))

#print axioms supply_batch_code
end ATG.Precision
