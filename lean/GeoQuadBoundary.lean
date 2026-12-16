import GeoQuadCycle
import GeoQuadCrossing
import GeoTransfer

/-! A cycle with perimeter twice the total width admits the exact
target inequality on its edges, even with arbitrary supply supports.
Intersecting diagonals certify this identity for Hilbert widths. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Ordinary Finset Filter Asymptotics

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

/-- Only the positive target terms must lie on the cycle. -/
theorem four_cycle_quote (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (boundary : ∀ a, t a ≠ 0 → CycleSite (T a)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k := by
  obtain ⟨Q,_,total,dom,quote⟩ := four_tree_quote P rel
  refine le_trans (le_of_eq (sum_congr rfl ?_)) quote
  intro a _
  by_cases active : t a = 0
  · simp [active]
  rw [cycle_width_eq total dom tight (boundary a active)]

theorem four_cycle_target [DecidableEq I] (P : Cuts (Fin 4)) (S : I → Finset (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (boundary : ∀ i, CycleSite (S i)) : P.TargetTest S :=
  fun _ _ _ rel => four_cycle_quote P tight (fun i _ => boundary i) rel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E)
    (crossing : ∃ t u : ℝ, t ∈ Set.Icc 0 1 ∧ u ∈ Set.Icc 0 1 ∧
      (1-t) • p 0 + t • p 2 = (1-u) • p 1 + u • p 3)
include crossing

theorem cycle_cuts :
    ∃ P : Cuts (Fin 4),
      (∀ s hs, width P.w s = hilbertWidth s hs p) ∧
      2 * width P.w univ =
        width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0} := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts p
  refine ⟨P,w,?_⟩
  rw [w univ univ_nonempty,pairs,pairs,pairs,pairs]
  exact hilbert_cycle p crossing

theorem four_hilbert_cycle_quote
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (boundary : ∀ a, t a ≠ 0 → CycleSite (T a)) (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) p ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) p) x (hilbertWidth univ univ_nonempty p) +
        (k : ℝ) * hilbertWidth univ univ_nonempty p := by
  obtain ⟨P,w,tight⟩ := cycle_cuts p crossing
  simp only [← w]
  exact four_cycle_quote P tight boundary rel

variable [DecidableEq I]

theorem four_hilbert_cycle_target (S : I → Finset (Fin 4))
    (boundary : ∀ i, CycleSite (S i)) :
    ∃ P : Cuts (Fin 4), (∀ s hs, width P.w s = hilbertWidth s hs p) ∧ P.TargetTest S := by
  obtain ⟨P,w,tight⟩ := cycle_cuts p crossing
  exact ⟨P,w,four_cycle_target P S tight boundary⟩

theorem four_hilbert_diagonal_target (S : I → Finset (Fin 4))
    (L : Finset (Fin 4)) (diag : L = {0,2} ∨ L = {1,3})
    (avoid : ∀ i, L ⊆ S i → S i = univ) :
    ∃ P : Cuts (Fin 4), (∀ s hs, width P.w s = hilbertWidth s hs p) ∧ P.TargetTest S := by
  obtain ⟨P,w,tight⟩ := cycle_cuts p crossing
  exact ⟨P,w,four_diagonal_target P tight S L diag avoid⟩

/-- High-precision spectral bound for the cycle with one diagonal.
Triples may use that diagonal as well. -/
theorem four_hilbert_diagonal_bound {K : Type} [RCLike K]
    {D : ℕ} {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis}
    (L : Finset (Fin 4)) (diag : L = {0,2} ∨ L = {1,3})
    (avoid : ∀ i, L ⊆ S i → S i = univ)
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
  obtain ⟨P,w,test⟩ := four_hilbert_diagonal_target p crossing S L diag avoid
  simp only [← w] at hw hp bound ⊢
  exact Cuts.high_precision active test hw hp base even grow hd growth hc bound fast err

#print axioms cycle_cuts
#print axioms four_cycle_quote
#print axioms four_cycle_target
#print axioms four_hilbert_cycle_quote
#print axioms four_hilbert_cycle_target
#print axioms four_hilbert_diagonal_target
#print axioms four_hilbert_diagonal_bound
end ATG.Geo
