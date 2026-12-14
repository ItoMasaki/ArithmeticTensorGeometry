import FlatLocal
import StarRestriction
import WireBoxes

/-! Separate the geometric comparison from existence of a spectrum.
A family of successful box constructions forces nonemptiness. -/
noncomputable section
namespace ATG.Wire
open ATG.Modular ATG.Flux ATG.ErrorSpectrum
variable {E T : Type} [PseudoMetricSpace E] [DecidableEq T] {S : System E T}

namespace Atlas
variable (A : Atlas S)

/-- For concrete tensor presentations, the original flat family is
compact without a numerical gathering premise. Nonemptiness is equivalent
to finite approximate realizability, even for an uncountable domain. -/
theorem represented_spectrum (o : E) (rep : A.Represented) :
    IsCompact {h | A.Flat h} ∧ ((∃ h, A.Flat h) ↔ S.Approximate) := by
  have g := A.gathering_of_represented o rep
  refine ⟨A.compact_flats o g,?_⟩
  rw [← A.exists_iff_approximate o]
  exact ⟨fun ⟨h,ok⟩ => ⟨h,ok,g.nonnegative h ok,g.move h ok⟩,fun ⟨h,ok⟩ => ⟨h,ok.1⟩⟩

/-- A dichotomy in the original flat family. The second branch gives a
finite obstruction and rules out every flat. -/
theorem maximum_or_obstruction (o : E) (rep : A.Represented) (t : T) :
    (∃ h, A.Flat h ∧ h t = A.optimum t ∧ ∀ k, A.Flat k → k t ≤ h t) ∨
    ((¬ ∃ h, A.Flat h) ∧ ∃ U, ∃ ε : ℝ, 0 < ε ∧ ∀ h, S.Image U h →
      ∃ x ∈ U, ∃ y ∈ U, ε < dist x y - h (S.wire x y)) := by
  by_cases ok : ∃ h, A.Flat h
  · exact .inl (A.attained o (A.gathering_of_represented o rep) ok t)
  · refine .inr ⟨ok,(A.obstruction o t).mp ?_⟩
    exact if_neg fun ⟨h,hh⟩ => ok ⟨h,hh.1⟩

#print axioms represented_spectrum
#print axioms maximum_or_obstruction
end Atlas

/-- Exactly the geometric and retained-cost input of modular_from_images. -/
def System.BoxInput (S : System E T) (t : Fin 4 → T) (o : E) (seed : Finset E)
    (e w : ℝ) (b q : ℕ) : Prop :=
  ∀ a u s : ℝ, alpha e < a → beta b q < u → a+u < 1 → 0 < s →
    ∀ V, seed ⊆ V → o ∈ V → (∀ i, S.sites (t i) ⊆ V) → ∀ m : ℕ,
      Nonempty (BoxesWith s (S.ImageUpper t V m a u s w))

namespace Atlas
variable [DecidableEq E] (A : Atlas S)
  {t : Fin 4 → T} {o : E} {seed : Finset E} {e w : ℝ} {b q : ℕ}

theorem comparison {P KL KG Δ : ℝ} (he : 0 ≤ e) (ht : 0 < theta e b q)
    (hl : 0 ≤ KL) (hg : 0 ≤ KG) (hd : 0 ≤ Δ)
    (boxes : S.BoxInput t o seed e w b q)
    (flat : ∀ i h, A.Admissible h → h (t i) ≤ System.ceilings w P KL KG Δ i) :
    theta e b q * (w-P) ≤ alpha e*KL + beta b q*KG +
      Δ*entropy (theta e b q) (alpha e) (beta b q) := by
  apply modular_from_boxes he ht hl hg hd
  intro a u s ha hu hau hs
  obtain ⟨V,sub,ho,cov,m,bound⟩ :=
    A.simultaneous_admissible t o seed (System.ceilings w P KL KG Δ) hs flat
  obtain ⟨B⟩ := boxes a u s ha hu hau hs V sub ho cov m
  exact ⟨B.mapUpper (S.sum_images t V m bound)⟩

/-- If there were no admissible flat, every pointwise upper bound would
be vacuous. Choosing P = w - 1 and zero other costs contradicts θ > 0. -/
theorem exists_of_boxes (he : 0 ≤ e) (ht : 0 < theta e b q)
    (boxes : S.BoxInput t o seed e w b q) : ∃ h, A.Admissible h := by
  by_contra empty
  have h := A.comparison (P := w-1) he ht (le_refl 0) (le_refl 0) (le_refl 0)
    boxes (fun _ h ok => (empty ⟨h,ok⟩).elim)
  linarith only [h,ht]

def extraCost (w : ℝ) (z : T) := max 0 (A.admissibleOptimum z - w)

/-- All four prices are now evaluated at attained optima. No spectrum
existence, global gathering or selector bound is supplied separately. -/
theorem modular_of_boxes (he : 0 ≤ e) (ht : 0 < theta e b q)
    (boxes : S.BoxInput t o seed e w b q) :
    theta e b q * (w-A.admissibleOptimum (t 0)) ≤
      alpha e*A.extraCost w (t 1) + beta b q*A.extraCost w (t 2) +
      A.admissibleOptimum (t 3)*entropy (theta e b q) (alpha e) (beta b q) := by
  obtain ⟨k,hk⟩ := A.exists_of_boxes he ht boxes
  have feas := (A.exists_iff_approximate o).mp ⟨k,hk⟩
  have upper (i : Fin 4) (h : T → ℝ) (ok : A.Admissible h) :
      h (t i) ≤ A.admissibleOptimum (t i) := by
    obtain ⟨_,_,eq,top⟩ := A.attained_of_approximate o feas (t i)
    exact (top h ok).trans_eq eq
  have hd := (hk.2.1 _).trans (upper 3 k hk)
  have correction (z : T) : A.admissibleOptimum z ≤ w + A.extraCost w z :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  refine A.comparison he ht (le_max_left _ _) (le_max_left _ _) hd boxes ?_
  intro i h ok
  apply (upper i h ok).trans
  fin_cases i
  · exact le_rfl
  · exact correction _
  · exact correction _
  · exact le_rfl

theorem modular_represented (he : 0 ≤ e) (ht : 0 < theta e b q)
    (rep : A.Represented) (boxes : S.BoxInput t o seed e w b q) :
    theta e b q * (w-A.optimum (t 0)) ≤
      alpha e*A.excess w (t 1) + beta b q*A.excess w (t 2) +
      A.optimum (t 3)*entropy (theta e b q) (alpha e) (beta b q) := by
  simpa only [extraCost,excess,A.agree (A.gathering_of_represented o rep)] using
    A.modular_of_boxes he ht boxes

#print axioms exists_of_boxes
#print axioms modular_of_boxes
#print axioms modular_represented
end Atlas
end ATG.Wire
