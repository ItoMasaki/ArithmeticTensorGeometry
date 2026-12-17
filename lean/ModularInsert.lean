import PrecisionRatePoint
import PrecisionRateAdjoin

/-! Inserting a site with a one-dimensional axis preserves the modular
order and carries a shared binary diagonal to the same support among
the old sites. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset Function
open scoped Classical

variable {ι : Type}

/-- The new site is `none`. The tensor at the old sites is unchanged. -/
def addSite (X : Based ι) : Based (Option ι) where
  axis a := a.elim Unit X.axis
  finite a := by
    cases a with
    | none => exact inferInstanceAs (Fintype Unit)
    | some i => exact X.finite i
  entries u := X.entries (fun i => u (some i))
  dyadic := by
    obtain ⟨b,h⟩ := X.dyadic
    exact ⟨b,fun u => h (fun i => u (some i))⟩

private def extendKey {X : Based ι} (x : Key X.axis) : Key (addSite X).axis
  | none => ()
  | some i => x i

theorem addSite_nonzero {X : Based ι} (h : ∃ x, X.entries x ≠ 0) :
    ∃ y, (addSite X).entries y ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  exact ⟨extendKey x,hx⟩

private def addSiteExtension (X Y : Based ι) :
    SiteExtension Embedding.some X Y (addSite X) (addSite Y) where
  read _ := id
  target_value _ := rfl
  pack := extendKey
  decode _ := id
  recover _ _ := rfl
  supply_value _ := rfl
  cover v _ := by
    refine ⟨fun i => v (some i),?_⟩
    funext a
    cases a with
    | some i => rfl
    | none => exact Subsingleton.elim (α := Unit) _ _

private theorem old_mem (s : Finset ι) (i : ι) :
    some i ∈ s.map Embedding.some ↔ i ∈ s := by simp

private def diagAxis (s : Finset ι) (m : ℕ) (a : Option ι) :
    (addSite (diag s m)).axis a ≃ (diag (s.map Embedding.some) m).axis a :=
  match a with
  | none =>
    { toFun := fun _ h => False.elim (by simp at h)
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := by intro v; funext h; simp at h }
  | some i =>
    { toFun := fun v h => v ((old_mem s i).mp h)
      invFun := fun z h => z ((old_mem s i).mpr h)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem diagShift (s : Finset ι) (u : Key (addSite (diag s 1)).axis) :
    (addSite (diag s 1)).entries u =
      (diag (s.map Embedding.some) 1).entries (fun i => diagAxis s 1 i (u i)) := by
  change (diag s 1).entries (fun i => u (some i)) = _
  rw [diag_entry, diag_entry]
  apply if_congr _ rfl rfl
  constructor
  · intro h i j hi hj
    cases i with
    | none => simp at hi
    | some i =>
      cases j with
      | none => simp at hj
      | some j => exact h i j ((old_mem s i).mp hi) ((old_mem s j).mp hj)
  · exact fun h i j hi hj =>
      h (some i) (some j) ((old_mem s i).mpr hi) ((old_mem s j).mpr hj)

variable [Fintype ι] [DecidableEq ι]

theorem addSite_mono : Monotone (addSite (ι := ι)) :=
  fun X Y h => (addSiteExtension X Y).mono h

theorem ModularPoint.addSite_diag (P : ModularPoint (Option ι)) (s : Finset ι) :
    P.Φ (addSite (diag s 1)) = P.Φ (diag (s.map Embedding.some) 1) :=
  P.congr (diagAxis s 1) (diagShift s)

#print axioms addSite_nonzero
#print axioms addSite_mono
#print axioms ModularPoint.addSite_diag
end ATG.Precision
