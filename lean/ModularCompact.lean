import ModularBounds
import Mathlib.Topology.Order.Compact

/-! The normalized modular spectrum on a fixed placement is a compact
space of actual evaluations. All coordinates, including zero tensors
and empty products and sums, participate in the closed laws. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def evaluations (ι : Type) [Fintype ι] [DecidableEq ι] : Set (Based ι → ℝ) :=
  Set.range (fun P : ModularPoint ι => P.Φ)

theorem closed_evaluations (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsClosed (evaluations ι) := by
  have eq : evaluations ι =
      {f | ∀ X Y : Based ι, X ≤ Y → f X ≤ f Y} ∩
      {f | ∀ (J : Type) [Fintype J] (X : J → Based ι), f (pointProd X) = ∏ j, f (X j)} ∩
      {f | ∀ [Nonempty ι] (J : Type) [Fintype J] (X : J → Based ι),
        f (pointSum X) = ∑ j, f (X j)} := by
    ext f
    constructor
    · rintro ⟨P,rfl⟩
      exact ⟨⟨fun _ _ h => P.mono h,fun _ _ X => P.product X⟩,fun _ _ X => P.sum X⟩
    · rintro ⟨⟨h,p⟩,s⟩
      exact ⟨⟨f,fun {X Y} => h X Y,fun {J} _ X => p J X,fun _ {J} _ X => s J X⟩,rfl⟩
  rw [eq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply X) (continuous_apply Y)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun X =>
      isClosed_eq (continuous_apply _) (continuous_finset_prod _ fun j _ => continuous_apply (X j))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun X =>
        isClosed_eq (continuous_apply _) (continuous_finset_sum _ fun j _ => continuous_apply (X j))

theorem compact_evaluations (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsCompact (evaluations ι) := by
  let box (X : Based ι) := Set.Icc (0 : ℝ) (Fintype.card (Key X.axis) : ℝ)
  have hc : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset (closed_evaluations ι)
  rintro _ ⟨P,rfl⟩ X _
  exact ⟨P.nonneg X,P.le_card X⟩

universe u
variable [Nonempty ι] {T : Type u}

/-- Failure of any (possibly infinite) prescription is detected by finitely
many tensors and one strictly positive relative tolerance. -/
theorem finite_gap (X : T → Based ι) (f : T → ℝ)
    (fail : ¬ ∃ P : ModularPoint ι, ∀ t, P.Φ (X t) = f t) :
    ∃ (s : Finset T) (σ : ℝ), 0 < σ ∧ ∀ P : ModularPoint ι, ∃ i ∈ s,
      (1+σ)*f i ≤ P.Φ (X i) ∨ (1+σ)*P.Φ (X i) ≤ f i := by
  classical
  let test (p : T × {ε : ℝ // 0 < ε}) : Set (Based ι → ℝ) :=
    {g | g (X p.1) ≤ (1+p.2.val)*f p.1} ∩ {g | f p.1 ≤ (1+p.2.val)*g (X p.1)}
  have closed (p) : IsClosed (test p) :=
    (isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (continuous_apply _)))
  by_contra! no
  have hf (i : T) : 0 ≤ f i := by
    obtain ⟨P,h⟩ := no {i} 1 one_pos
    have hh := (h i (mem_singleton_self _)).1
    linarith [P.nonneg (X i)]
  have good (s : Finset (T × {ε : ℝ // 0 < ε})) :
      (evaluations ι ∩ ⋂ p ∈ s, test p).Nonempty := by
    let m := s.image (fun p => p.2.val) ∪ {1}
    have ne : m.Nonempty := ⟨1,by simp [m]⟩
    have pos : 0 < m.min' ne := by
      have mem := m.min'_mem ne
      rcases mem_union.mp mem with h|h
      · obtain ⟨p,_,e⟩ := mem_image.mp h
        exact e ▸ p.2.property
      · rw [mem_singleton.mp h]
        exact one_pos
    obtain ⟨P,h⟩ := no (s.image Prod.fst) _ pos
    refine ⟨P.Φ,⟨P,rfl⟩,Set.mem_iInter₂.mpr fun p hp => ?_⟩
    have le : 1 + m.min' ne ≤ 1 + p.2.val :=
      add_le_add le_rfl (min'_le m p.2.val (mem_union_left _ (mem_image_of_mem (fun q => q.2.val) hp)))
    obtain ⟨a,b⟩ := h p.1 (mem_image_of_mem _ hp)
    exact ⟨a.le.trans (mul_le_mul_of_nonneg_right le (hf _)),
      b.le.trans (mul_le_mul_of_nonneg_right le (P.nonneg _))⟩
  obtain ⟨_,⟨P,rfl⟩,h⟩ := (compact_evaluations ι).inter_iInter_nonempty test closed good
  apply fail
  refine ⟨P,fun i => ?_⟩
  have bound (a b : ℝ) (hb : 0 ≤ b) (le : ∀ ε : ℝ, 0 < ε → a ≤ (1+ε)*b) : a ≤ b := by
    apply le_of_forall_pos_le_add
    intro ε he
    have q := le (ε/(b+1)) (by positivity)
    have id : ε/(b+1) * (b+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [show 0 < ε/(b+1) by positivity]
  exact le_antisymm (bound _ _ (hf i) fun ε he => (Set.mem_iInter.mp h (i,⟨ε,he⟩)).1)
    (bound _ _ (P.nonneg _) fun ε he => (Set.mem_iInter.mp h (i,⟨ε,he⟩)).2)

#print axioms closed_evaluations
#print axioms compact_evaluations
#print axioms finite_gap
end ATG.Precision.ModularPoint
