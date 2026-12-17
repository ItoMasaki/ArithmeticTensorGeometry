import GeoBudgetCut

/-! A supply with no active internal label still carries the common branch
tag. Its letters can feed any one nonempty support. This forces a minimum
overhead in every peak test and gives equality for a common crossing cut. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Copy one common branch tag to exactly the sites in the chosen support.
No other branch needs a nonempty support. -/
theorem target_of_branch_tags (S : I → Finset ι) (a : I) (ha : (S a).Nonempty)
    (m : ℕ) (fit : 2^m ≤ Fintype.card I) :
    target S (fun j => if j = a then m else 0) ≤ supply S (fun _ => 0) 0 := by
  obtain ⟨o,ho⟩ := ha
  let t := fun j => if j = a then m else 0
  let Z := Fin (2^t a)
  have size : Fintype.card Z ≤ Fintype.card I := by simpa [Z,t] using fit
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le size
  let X := target S t
  let Y := supply S (fun _ => 0) 0
  let letter (z : Z) : Key Y.axis :=
    fun _ => (0,⟨pack z,fun _ => 0⟩)
  let f : Maps X.axis Y.axis Unit := fun i _ u v =>
    if ∃ z : Z, pack z = v.2.1 ∧ ∀ h : i ∈ S a, u a h = z then 1 else 0
  have bounded : Bounded 0 f := by
    intro i j x y
    unfold f
    split
    · exact Height.one _
    · exact Height.zero _
  refine Rel.of_exact X.dyadic Y.dyadic bounded ?_
  funext u
  let z : Z := u o a ho
  have entry : Y.entries (letter z) = 1 := by
    apply if_pos
    exact ⟨0,pack z,0,fun _ => rfl⟩
  have active (y : Key Y.axis)
      (nz : (∏ i, f i default (u i) (y i)) * Y.entries y ≠ 0) :
      y = letter z ∧ Agree S (fun j => 2^t j) u := by
    have common : ∃ (j : Fin (2^0)) (p : I) (v : Fin (2^(0:ℕ))),
        ∀ i, y i = (j,⟨p,fun _ => v⟩) := by
      by_contra h
      exact nz (mul_eq_zero_of_right _ (if_neg h))
    obtain ⟨j,p,v,hy⟩ := common
    have matched (i : ι) : ∃ w : Z, pack w = p ∧ ∀ h : i ∈ S a, u i a h = w := by
      have ne := (prod_ne_zero_iff.mp (left_ne_zero_of_mul nz)) i (mem_univ _)
      rw [hy i] at ne
      exact of_not_not (fun bad => ne (if_neg bad))
    obtain ⟨w,tag,hw⟩ := matched o
    have key : pack z = p := (congrArg pack (hw ho)).trans tag
    refine ⟨?_,?_⟩
    · funext i
      rw [hy i,← key,show j = 0 from @Subsingleton.elim (Fin 1) _ _ _,
        show v = 0 from @Subsingleton.elim (Fin 1) _ _ _]
    intro b i i' hi hi'
    by_cases eq : b = a
    · subst b
      obtain ⟨s,hs,h⟩ := matched i
      obtain ⟨s',hs',h'⟩ := matched i'
      exact (h hi).trans ((pack.injective (hs.trans hs'.symm)).trans (h' hi').symm)
    have unique : Subsingleton (Fin (2^t b)) := by
      rw [show t b = 0 from if_neg eq,pow_zero]
      infer_instance
    exact unique.elim _ _
  rw [run,Fintype.sum_unique,sum_eq_single (letter z)]
  · change _ = if Agree S (fun j => 2^t j) u then (1:ℚ) else 0
    split
    · rename_i agree
      rw [entry,mul_one]
      exact prod_eq_one fun i _ => if_pos ⟨z,rfl,fun hi => agree a i o hi ho⟩
    · rename_i no
      exact of_not_not fun nz => no (active _ nz).2
  · intro y _ ne
    exact of_not_not fun nz => ne (active _ nz).1
  · simp

variable [Nonempty I]

theorem branch_tag_lower {S : I → Finset ι} {w : I → ℝ} {δ C : ℝ}
    (test : PeakTest S w δ C) (a : I) (ha : (S a).Nonempty) :
    w a * (Nat.log 2 (Fintype.card I) : ℝ) ≤ C := by
  have rel := target_of_branch_tags S a ha _ (Nat.pow_log_le_self 2 Fintype.card_pos.ne')
  have h := test _ _ _ rel
  simpa [demandCost,peakCost,ite_mul,mul_comm] using h

variable [Nonempty ι]

theorem crossing_peak_iff (S : I → Finset ι) (L : Finset ι)
    (all : ∀ i, Cross L (S i)) {r δ C : ℝ} (hr : 0 < r) (hδ : r ≤ δ) :
    PeakTest S (fun _ => r) δ C ↔ r * (Nat.log 2 (Fintype.card I) : ℝ) ≤ C := by
  constructor
  · intro test
    obtain ⟨a⟩ := ‹Nonempty I›
    obtain ⟨⟨i,hi,_⟩,_⟩ := all a
    exact branch_tag_lower test a ⟨i,hi⟩
  intro h t x k rel
  exact (crossing_peak_integer S L all hr hδ t x k rel).trans
    (add_le_add_right (add_le_add_left h _) _)

#print axioms target_of_branch_tags
#print axioms branch_tag_lower
#print axioms crossing_peak_iff
end ATG.Geo
