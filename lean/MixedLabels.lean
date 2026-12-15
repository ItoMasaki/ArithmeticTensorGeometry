import MixedLower
import SmallDemand

/-! Restrict the comparison to the pinned axes before summing the
errors. Thus the required precision depends only on shared labels. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  {J : ι → Type} [∀ i, Fintype (J i)] {h : ι → ℕ} {q : ℕ}
  (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) (m : ℕ)
  {Y : Tensor (Axis (labels S d).axis m)}

include hd

/-- Any approximation with both high and low errors incurs this
normalized loss, even when each site uses a different height budget. -/
theorem labels_mixed_lower (dec : BoundedSlices Y J h)
    (acc : Accuracy q (power (labels S d).entries m) Y)
    (tiny : (∏ i, siteDim S d i ^ m) < 2^q) :
    1 ≤ normalizedLoss (fun i => siteDim S d i ^ m) (fun i => Fintype.card (J i)) h := by
  obtain ⟨e,he⟩ := pin_embedding S d hd m
  let A := Axis (labels (core S) d).axis m
  let lift (x : Key A) := fun i => e i (x i)
  have pinned : Accuracy q (power (labels (core S) d).entries m) (fun x => Y (lift x)) := by
    intro x
    rw [← he x]
    exact acc (lift x)
  have size : Fintype.card (Key A) < 2^q := by
    rw [Fintype.card_pi]
    simpa only [A,siteDim_power] using tiny
  obtain ⟨gram,pos⟩ := labels_gram (core S) d hd (core_shared S)
  obtain ⟨iso,positive⟩ := gram_power gram pos m
  have lower := mixed_lower iso positive (labels_height_zero (core S) d m)
    (dec.select (fun i => e i)) pinned size
  simpa only [siteDim_power] using lower

theorem labels_mixed_bits (dec : BoundedSlices Y J h)
    (acc : Accuracy q (power (labels S d).entries m) Y)
    (tiny : (∏ i, siteDim S d i ^ m) < 2^q) :
    1 ≤ ∑ i, (↑(Fintype.card (J i) *
      (2*h i + Nat.clog 2 (siteDim S d i ^ m) + 1) : ℕ) : ℝ) / (siteDim S d i ^ m : ℕ) :=
  mixed_bits _ _ _ (labels_mixed_lower S d hd m dec acc tiny)

#print axioms labels_mixed_lower
#print axioms labels_mixed_bits
end ATG.Slices
