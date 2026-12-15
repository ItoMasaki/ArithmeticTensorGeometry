import MixedLabels
import SliceWords

/-! Wordwise singleton cuts for a mixed-error comparison. The demand
and supply may use different label families and powers. The chosen
site determines both the size of a word and its normalized weight. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

noncomputable def mixedWeight (D h : ℕ) : ℝ :=
  (↑(2*h + Nat.clog 2 D + 1 : ℕ) : ℝ) / D

theorem mixed_word_lower {ι I U J : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype I] [Fintype U] [DecidableEq U] [Fintype J]
    (S : I → Finset ι) (x : I → ℕ) (k n : ℕ)
    (T : U → Finset ι) (d : U → ℕ) (hd : ∀ u, 0 < d u) (m : ℕ)
    (p : (Fin n → I) → ι) (proper : ∀ w, Cross {p w} univ)
    (f : Maps (Axis (labels T d).axis m) (Axis (supply S x k).axis n) J)
    {K q : ℕ} (b : ι → ℕ) (bound : Bounded K f)
    (size : ∀ i, Fintype.card (Axis (supply S x k).axis n i) ≤ 2^(b i))
    (acc : Accuracy q (power (labels T d).entries m)
      (run f (power (supply S x k).entries n)))
    (tiny : (∏ i, siteDim T d i ^ m) < 2^q) :
    1 ≤ (Fintype.card J : ℝ) * ∑ w : Fin n → I,
      mixedWeight (siteDim T d (p w) ^ m) (K + b (p w)) *
        (↑(∏ j, (2^k * 2^(if Cross {p w} (S (w j)) then x (w j) else 0)) : ℕ) : ℝ) := by
  obtain ⟨L,inst,F,G,hf,hg,eq,card⟩ := supply_factors S x k n p proper f
  have dec : BoundedSlices (run f (power (supply S x k).entries n)) L (fun i => K + b i) :=
    ⟨F,G,hf K b bound size,hg,eq⟩
  rw [← card (fun i => mixedWeight (siteDim T d i ^ m) (K + b i))]
  refine (labels_mixed_bits T d hd m dec acc tiny).trans_eq (sum_congr rfl fun i _ => ?_)
  rw [Nat.cast_mul, mixedWeight, mul_comm _ (Fintype.card (L i) : ℝ), mul_div_assoc]

#print axioms mixed_word_lower
end ATG.Slices
