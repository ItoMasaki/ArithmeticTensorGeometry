import GeoFourApprox
import GeoHilbert
import GeoTransfer

/-! Four sites in a real inner product space, allowing coincident
points. The exact result concerns supply branches with no active
two-site labels. The factor-two bound has no such hypothesis. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

variable {A I E : Type} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

theorem four_hilbert_quote_no_pair (p : Fin 4 → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (no : ∀ i, x i ≠ 0 → (S i).card ≠ 2) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w]
  exact four_quote_no_pair P no rel

theorem four_hilbert_quote_le_twice (p : Fin 4 → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤ 2 *
      (sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p) := by
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w]
  exact four_quote_le_twice P rel

theorem four_bound_no_pair [DecidableEq I] {K : Type} [RCLike K]
    {D : ℕ} {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}
    (no : ∀ i, (S i).card ≠ 2) (p : Fin 4 → E)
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
  exact Cuts.high_precision active (four_target_no_pair P S no) hw hp base even
    grow hd growth hc bound fast err

#print axioms four_hilbert_quote_no_pair
#print axioms four_hilbert_quote_le_twice
#print axioms four_bound_no_pair
end ATG.Geo
