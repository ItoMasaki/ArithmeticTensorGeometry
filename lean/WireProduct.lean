import WireOptimum

/-! Interpret the length sum by an actual product of nonzero elements
in the semiring of an image chart. -/
noncomputable section
namespace ATG.Wire
open Finset

namespace Chart
variable {T : Type} (C : Chart T)

/-- Additivity on nonzero products also holds at scale zero. -/
theorem product_value {h : T → ℝ} (spec : C.Spectral h) {I : Type}
    (a : I → C.R) (nonzero : ∀ i, a i ≠ 0) (s : Finset I) :
    (∏ i ∈ s, a i) ≠ 0 ∧ h (C.idx (∏ i ∈ s, a i)) = ∑ i ∈ s, h (C.idx (a i)) := by
  classical
  have laws := (C.spectral_iff h).mp spec
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact ⟨C.algebraic.unit,laws _ .unit⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    refine ⟨C.algebraic.prod _ _ (nonzero i) ih.1,?_⟩
    rw [← ih.2]
    exact laws _ (.product (nonzero i) ih.1)

end Chart

namespace Atlas
universe u
variable {E T : Type} [PseudoMetricSpace E] [DecidableEq T] {S : System E T}
    (A : Atlas S) {V : Finset E} {Y : Type u} [PseudoMetricSpace Y]

/-- The diagonal entries represent unit wires. The two orders of a
distinct pair represent two copies. -/
def probe (C : Chart T) (edge : ↥V → ↥V → C.R) (m : ℕ) : C.R :=
  ∏ i : Fin m × ↥V × ↥V, edge i.2.1 i.2.2

theorem probe_value {f : ↥V → Y} {h : T → ℝ} (p : A.Pullback V f h)
    (C : Chart T) (mem : C ∈ A.charts) (supp : C.Supported S V)
    (edge : ↥V → ↥V → C.R) (nz : ∀ x y, edge x y ≠ 0)
    (ids : ∀ x y, C.idx (edge x y) = S.wire x y) (m : ℕ) :
    probe C edge m ≠ 0 ∧ h (C.idx (probe C edge m)) = m * mappedCost f := by
  have prod := C.product_value (p.spectral.1 C mem supp)
    (fun i : Fin m × ↥V × ↥V => edge i.2.1 i.2.2) (fun i => nz _ _) univ
  refine ⟨prod.1,prod.2.trans ?_⟩
  simp only [Fintype.sum_prod_type,ids,p.wire,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

/-- A single product-shaped certificate for all requested upper bounds,
whenever the image chart realizes the binary wires. -/
theorem transfer_product [DecidableEq E] {I : Type} [Fintype I] (t : I → T)
    (o : E) (seed : Finset E) (b : I → ℝ) {ε : ℝ} (he : 0 < ε)
    (flat : ∀ i h, A.Flat h → h (t i) ≤ b i) :
    ∃ V, seed ⊆ V ∧ o ∈ V ∧ (∀ i, S.sites (t i) ⊆ V) ∧
      ∃ m : ℕ, ∀ (X : Type u) [PseudoMetricSpace X] (f : ↥V → X) (h : T → ℝ),
        A.Pullback V f h → ∀ C ∈ A.charts, C.Supported S V →
        ∀ edge : ↥V → ↥V → C.R, (∀ x y, edge x y ≠ 0) →
          (∀ x y, C.idx (edge x y) = S.wire x y) →
          probe C edge m ≠ 0 ∧ ∀ i, h (t i) + h (C.idx (probe C edge m)) ≤
            b i + ε + m * cost V := by
  obtain ⟨V,sub,ho,cov,m,test⟩ := A.simultaneous t o seed b he flat
  refine ⟨V,sub,ho,cov,m,?_⟩
  intro X inst f h p C mem supp edge nz ids
  obtain ⟨ne,eq⟩ := A.probe_value p C mem supp edge nz ids m
  refine ⟨ne,fun i => ?_⟩
  rw [eq]
  exact test X f h p i

#print axioms Chart.product_value
#print axioms probe_value
#print axioms transfer_product
end Atlas
end ATG.Wire
