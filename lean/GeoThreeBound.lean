import GeoThreeTarget
import GeoTransfer
import GeoHilbert

/-! Arbitrary placements on up to three sites in a real inner product
space. The price comparison itself allows coincident points. The
high-precision transfer retains its positive-width hypotheses. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

variable {ι I E : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : I → Finset ι}

theorem three_hilbert_quote [Nonempty ι] {A : Type} [Fintype A] [DecidableEq A]
    {T : A → Finset ι} (small : Fintype.card ι ≤ 3) (p : ι → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    {t : A → ℕ} {x : I → ℕ} {k : ℕ} (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w]
  exact three_quote P small rel

theorem three_bound [Nontrivial ι] [DecidableEq I] {K : Type} [RCLike K]
    {D : ℕ} {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}
    (small : Fintype.card ι ≤ 3) (p : ι → E)
    (active : Active K S) (hs : ∀ i, (S i).Nonempty)
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p) (hp : 0 < hilbertWidth univ univ_nonempty p)
    (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m)
    (bound : ∀ m, SpectralBound (spectrum K S active)
      (fun i => hilbertWidth (S i) (hs i) p) (Y m) (c m))
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * hilbertWidth (S i) (hs i) p) -
      (c m + bits (2+h m) * hilbertWidth univ univ_nonempty p))) =o[atTop]
        (fun m => (n m : ℝ)) := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w] at hw hp bound ⊢
  exact Cuts.high_precision active (three_target P S small) hw hp base even
    grow hd growth hc bound fast err

#print axioms three_hilbert_quote
#print axioms three_bound
end ATG.Geo
