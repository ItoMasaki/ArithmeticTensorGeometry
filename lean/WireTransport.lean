import WireMetric
import WireSpace

/-! Joint extension on a finite list of placement slots. The tensor
coordinates and charts on this list may be infinite in number. -/
noncomputable section
namespace ATG.Wire
open UniformSpace Finset
variable {ι X T : Type} [Fintype ι] [PseudoMetricSpace X]

/-- The spectral conditions on a placement include compatibility
between charts and the metric on binary wires, even for repeated points. -/
def OnPlacement (charts : Set (Chart T)) (extra : Set (Rule T)) (wire : ι → ι → T)
    (x : ι → X) (h : T → ℝ) : Prop :=
  (∀ C ∈ charts, C.Spectral h) ∧ (∀ r ∈ extra, r.Holds h) ∧
    ∀ i j, h (wire i j) = dist (x i) (x j)

theorem complete_spectral (charts : Set (Chart T)) (extra : Set (Rule T))
    (wire : ι → ι → T) (w : T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i)
    (H : T → (ι → X) → ℝ) (move : ∀ t, Transport (w t) (H t))
    (ok : ∀ x, OnPlacement charts extra wire x (fun t => H t x)) :
    ∃ G : T → (ι → Completion X) → ℝ,
      (∀ t, Continuous (G t) ∧ (∀ x, G t (completed x) = H t x) ∧ Transport (w t) (G t)) ∧
      ∀ x, OnPlacement charts extra wire x (fun t => G t x) := by
  choose G spec using fun t => completion_extension (hw t) (move t)
  have hc : Continuous (fun x t => G t x) := continuous_pi fun t => (spec t).1
  refine ⟨G,fun t => ⟨(spec t).1,(spec t).2.1,(spec t).2.2.1⟩,?_⟩
  intro x
  refine completed_dense.induction_on (p := fun x =>
    OnPlacement charts extra wire x (fun t => G t x)) x ?_ ?_
  · unfold OnPlacement
    simp only [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun C => isClosed_iInter fun _ =>
      C.closed.preimage hc) (IsClosed.inter (isClosed_iInter fun r =>
      isClosed_iInter fun _ => r.closed.preimage hc) ?_)
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (spec (wire i j)).1 ((continuous_apply i).dist (continuous_apply j))
  · intro y
    have eq : (fun t => G t (completed y)) = (fun t => H t y) := funext fun t => (spec t).2.1 y
    rw [eq]
    exact ⟨(ok y).1,(ok y).2.1,fun i j => by
      simpa only [completed,Completion.dist_eq] using (ok y).2.2 i j⟩

namespace Atlas
variable {E : Type} [PseudoMetricSpace E] [DecidableEq T] {S : System E T} (A : Atlas S)

/-- One leg per occupied site, after grouping. Moving the legs to one
point of value zero gives the gathering estimate used in the transfer. -/
theorem of_transport {U : Finset E} {f : ↥U → X} {h : T → ℝ}
    (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (wire : ∀ x y : ↥U, h (S.wire x y) = dist (f x) (f y))
    (spectral : A.Local U h) (pos : ∀ t, Rule.positive t ∈ S.rules)
    (move : ∀ t (inside : S.sites t ⊆ U), ∃ H : (↥(S.sites t) → X) → ℝ,
      h t = H (fun x => f ⟨x.val,inside x.property⟩) ∧
      (∀ y, H (fun _ => y) = 0) ∧ Transport (fun x : ↥(S.sites t) => S.load t x) H) :
    A.Pullback U f h := by
  refine ⟨short,wire,spectral,?_,?_⟩
  · intro t ht
    exact (A.local_iff U h).mp spectral _ (pos t) (by simpa [Rule.uses] using ht)
  intro o ho t ht
  obtain ⟨H,eq,zero,trans⟩ := move t ht
  have bound := trans (fun x => f ⟨x.val,ht x.property⟩) (fun _ => f ⟨o,ho⟩)
  rw [zero, sub_zero, ← eq] at bound
  apply (le_abs_self _).trans
  apply bound.trans
  rw [← sum_attach (S.sites t) (fun x => S.load t x * h (S.wire x o))]
  apply sum_le_sum
  intro x _
  rw [mul_comm, ← wire]

#print axioms complete_spectral
#print axioms of_transport
end Atlas
end ATG.Wire
