import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
Boundary codes for an oriented label. Each check owns its maximizing symbol.
An internal source reads an earlier symbol copied by a tile. Renamings at both
ends of a connection compose into the permutation on that incoming port.
-/
noncomputable section
namespace ATG.Boundary

structure Sweep (V J X A : Type) where
  source : V → J → V ⊕ X
  level : V → ℕ
  earlier : ∀ v j u, source v j = Sum.inl u → level u < level v
  incoming : V → J → Equiv.Perm A
  outgoing : V → Equiv.Perm A

namespace Sweep
variable {V J X A : Type} [Fintype J] [AddCommGroup A] (s : Sweep V J X A)

/-- Check equation in the additive alphabet, for instance ℤ/qℤ. -/
def Valid (x : X → A) (z : V → A) : Prop :=
  ∀ v, s.outgoing v (z v) + ∑ j, s.incoming v j (Sum.elim z x (s.source v j)) = 0

private def read (x : X → A) (v : V) (rec : ∀ u, s.level u < s.level v → A)
    (j : J) : A :=
  match h : s.source v j with
  | .inl u => rec u (s.earlier v j u h)
  | .inr i => x i

/-- Evaluate in increasing level order, including checks on the outer boundary. -/
def solve (x : X → A) : V → A :=
  (measure s.level).wf.fix fun v rec =>
    (s.outgoing v).symm (-(∑ j, s.incoming v j (s.read x v rec j)))

theorem valid_solve (x : X → A) : s.Valid x (s.solve x) := by
  intro v
  have hr (j : J) : s.read x v (fun u _ => s.solve x u) j =
      Sum.elim (s.solve x) x (s.source v j) := by
    unfold read
    split <;> rename_i _ heq <;> simp [heq]
  rw [show s.solve x v = (s.outgoing v).symm
    (-(∑ j, s.incoming v j (s.read x v (fun u _ => s.solve x u) j))) from
      WellFounded.fix_eq _ _ _, Equiv.apply_symm_apply]
  simp only [hr, neg_add_cancel]

theorem eq_solve {x : X → A} {z : V → A} (h : s.Valid x z) : z = s.solve x := by
  funext v
  induction v using (measure s.level).wf.induction with
  | h v ih =>
    have hs (j : J) : Sum.elim z x (s.source v j) = Sum.elim (s.solve x) x (s.source v j) := by
      cases e : s.source v j with
      | inl u => exact ih u (s.earlier v j u e)
      | inr i => rfl
    have eq := h v
    simp only [hs] at eq
    exact (s.outgoing v).injective (add_right_cancel (eq.trans (s.valid_solve x v).symm))

theorem unique (x : X → A) : ∃! z, s.Valid x z :=
  ⟨s.solve x, s.valid_solve x, fun _ h => s.eq_solve h⟩

#print axioms unique

variable {Y : Type} [Fintype V] [Fintype A] (out : (V → A) → (Y → A))
  (σ : (X → A) → (V → A) → Bool)

/-- Sum signed contributions over all internal assignments.
The sign can depend on every input and internal symbol. -/
def coefficient (x : X → A) (y : Y → A) : ℤ := by
  classical
  exact ∑ z : V → A, if s.Valid x z ∧ out z = y then (if σ x z then 1 else -1) else 0

open scoped Classical in
theorem coefficient_eq (x : X → A) (y : Y → A) :
    s.coefficient out σ x y =
    if out (s.solve x) = y then (if σ x (s.solve x) then 1 else -1) else 0 := by
  classical
  unfold coefficient
  rw [Finset.sum_eq_single (s.solve x)]
  · simp [s.valid_solve]
  · intro z _ hz
    exact if_neg fun h => hz (s.eq_solve h.1)
  · simp

theorem coefficient_values (x : X → A) (y : Y → A) :
    s.coefficient out σ x y = 0 ∨ s.coefficient out σ x y = 1 ∨ s.coefficient out σ x y = -1 := by
  rw [s.coefficient_eq]
  split
  · split <;> simp
  · simp

theorem support_iff (x : X → A) (y : Y → A) :
    s.coefficient out σ x y ≠ 0 ↔ out (s.solve x) = y := by
  rw [s.coefficient_eq]
  split <;> simp_all
  split <;> norm_num

abbrev Support := {p : (X → A) × (Y → A) // s.coefficient out σ p.1 p.2 ≠ 0}

/-- On the support, projection onto the incoming coordinates is a bijection. -/
def projection : s.Support out σ ≃ (X → A) where
  toFun p := p.val.1
  invFun x := ⟨(x, out (s.solve x)), (s.support_iff out σ x _).mpr rfl⟩
  left_inv p := Subtype.ext <| Prod.ext rfl ((s.support_iff out σ _ _).mp p.property)
  right_inv _ := rfl

#print axioms coefficient_values
#print axioms projection

open scoped Classical
variable [Fintype X] [Fintype Y]

theorem support_size :
    Fintype.card (s.Support out σ) = Fintype.card A ^ Fintype.card X := by
  rw [Fintype.card_congr (s.projection out σ), Fintype.card_fun]

omit [Fintype X] in
theorem row_mass (x : X → A) :
    ∑ y : Y → A, (s.coefficient out σ x y)^2 = 1 := by
  rw [Finset.sum_eq_single (out (s.solve x))]
  · rw [s.coefficient_eq, if_pos rfl]
    split <;> norm_num
  · intro y _ hy
    rw [s.coefficient_eq, if_neg (Ne.symm hy)]
    norm_num
  · simp

theorem mass :
    ∑ x : X → A, ∑ y : Y → A, (s.coefficient out σ x y)^2 =
      (Fintype.card A : ℤ) ^ Fintype.card X := by
  simp only [s.row_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
    mul_one, Nat.cast_pow]

#print axioms support_size
#print axioms mass
end Sweep
end ATG.Boundary
