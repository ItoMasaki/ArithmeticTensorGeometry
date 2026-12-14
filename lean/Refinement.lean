import Bounds

/-!
An optimizer may propose arbitrary matrices, independently on either side.
The model starts after conversion to exact scalars. No property of the loss,
gradient steps, rounding scheme or convergence is assumed. The equality tests
are mathematical predicates, not an implementation of a decision procedure.
-/

noncomputable section
namespace ATG.Refinement
open LocalMaps Classical

variable {n : ℕ} {K : Type} [Field K] {T : Placed n K}

/-- A proposed extraction or reconstruction carries no proof of correctness. -/
inductive Trial (T : Placed n K) where
  | lower (d : Label n) (xs : Sparse (fun i => Fin (T.dim i)) K)
      (M : Maps (fun i => Fin (T.dim i)) (fun i => Fin (d.dim i)) K)
  | upper (d : Label n)
      (M : Maps (fun i => Fin (d.dim i)) (fun i => Fin (T.dim i)) K)

def valid : Trial T → Prop
  | .lower d xs M => coeff xs = T.data ∧
      ∀ j, contract (List.finRange n) M xs j = d.tensor.data j
  | .upper d M => reconstruct d T M = T.data

variable {F : Type} (P : Family n K F)

/-- Replace only the proposed endpoint, and only on strict improvement. -/
def update (c : Certificate T) : Trial T → Certificate T
  | .lower d xs M =>
    if h : valid (.lower d xs M : Trial T) ∧ c.lower.price P.Δ < d.price P.Δ then
      ⟨d, c.upper, lower_witness T d xs M h.1.1 h.1.2, c.build⟩
    else c
  | .upper d M =>
    if h : valid (.upper d M : Trial T) ∧ d.price P.Δ < c.upper.price P.Δ then
      ⟨c.lower, d, c.extract, upper_witness d T M h.1⟩
    else c

theorem reject (c : Certificate T) (t : Trial T) (bad : ¬ valid t) :
    update P c t = c := by
  cases t <;> simp [update, bad]

theorem update_nested (c : Certificate T) (t : Trial T) :
    c.lower.price P.Δ ≤ (update P c t).lower.price P.Δ ∧
    (update P c t).upper.price P.Δ ≤ c.upper.price P.Δ := by
  cases t <;> simp only [update] <;> split
  · rename_i h
    exact ⟨h.2.le, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · rename_i h
    exact ⟨le_rfl, h.2.le⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Any finite continuation preserves or tightens each bound. -/
theorem nested (c : Certificate T) (ts : List (Trial T)) :
    c.lower.price P.Δ ≤ (ts.foldl (update P) c).lower.price P.Δ ∧
    (ts.foldl (update P) c).upper.price P.Δ ≤ c.upper.price P.Δ := by
  induction ts generalizing c with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons t ts ih =>
    obtain ⟨lo, hi⟩ := update_nested P c t
    obtain ⟨lo', hi'⟩ := ih (update P c t)
    exact ⟨lo.trans lo', hi'.trans hi⟩

variable [Nonempty F]

theorem sound (c : Certificate T) (ts : List (Trial T)) :
    (ts.foldl (update P) c).lower.price P.Δ ≤ spectralValue P T ∧
    spectralValue P T ≤ (ts.foldl (update P) c).upper.price P.Δ :=
  sandwich P T (ts.foldl (update P) c)

theorem exact_value (c : Certificate T) (ts : List (Trial T))
    (closed : (ts.foldl (update P) c).lower.price P.Δ =
      (ts.foldl (update P) c).upper.price P.Δ) :
    spectralValue P T = (ts.foldl (update P) c).lower.price P.Δ := by
  obtain ⟨lo, hi⟩ := sound P c ts
  exact le_antisymm (hi.trans_eq closed.symm) lo

#print axioms reject
#print axioms nested
#print axioms sound
#print axioms exact_value

end ATG.Refinement
