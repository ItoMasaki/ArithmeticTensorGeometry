import PrecisionRebatchRel
import PrecisionBatch

/-! Repeating a modular comparison r times requires space for the
visible selector and branch words. One extra copy of each alphabet
suffices to absorb rounding in the assignment of supply positions. -/
namespace ATG.Precision
open ATG.ModOrder

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I]

theorem rebatch_card (S : I → Finset ι) (t x : I → ℕ) (k r l : ℕ)
    (hr : 0 < r) (hc : (2^k * Fintype.card I)^r ≤ 2^l)
    (rel : target S t ≤ supply S x k) :
    target S (fun i => t i * r) ≤ supply S (fun i => x i * (r+1)) l :=
  rebatch_rel hr rel (unbatch_words S t r) (supply_batch_code S x k r l hr hc)

#print axioms rebatch_card
end ATG.Precision
