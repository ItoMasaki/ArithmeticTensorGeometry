import ModularRounding
import ModularInterval

/-! Reduction of segment insertion to two order-theoretic inputs. The
contraction that eliminates the new site must still be proved at the
level of witnesses carrying both errors. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a b : ι)
    {ρ : ℝ} {n : ℕ} (v : Fin n ↪ Mark ι) (C : Comparison n)

omit [Fintype ι] in
def contractedLeft (a b : ι) (ρ : ℝ) (v : Fin n ↪ Mark ι) (C : Comparison n) :=
  pointSum fun _ : Fin C.copies => roundedBundle a b ρ v (fun _ => C.e)

omit [Fintype ι] in
def contractedRight (a b : ι) (ρ : ℝ) (v : Fin n ↪ Mark ι) (C : Comparison n) :=
  pointSum fun j => pointSum fun _ : Fin (C.counts j) => roundedBundle a b ρ v (C.altered j)

variable (P : ModularPoint ι)

theorem contracted_left_value (ρ : ℝ) (h : (↑(wires ι) : Set _) ⊆ Set.range v) :
    P.Φ (contractedLeft a b ρ v C) = C.lhs (P.request a b ρ ∘ v) := by
  rw [contractedLeft,P.sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    P.eval_balanced a b v ρ h]
  rfl

theorem contracted_right_bound (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    P.Φ (contractedRight a b ρ v C) ≤ 2 * C.rhs (P.request a b ρ ∘ v) := by
  rw [contractedRight,P.sum,Comparison.rhs,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [P.sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (P.eval_rounded_le a b v (C.altered j) lo hi)
    (Nat.cast_nonneg _)

/-- A statement about the dyadic modular order alone. No spectral
point, prescribed value or metric is involved in this input. -/
def EliminatesSite (a b : ι) (ρ : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n ↪ Mark ι) (C : Comparison n), (↑(wires ι) : Set _) ⊆ Set.range v →
    C.left (probe a b ∘ v) ≤ C.right (probe a b ∘ v) →
    contractedLeft a b ρ v C ≤ contractedRight a b ρ v C

theorem insert_of_elimination (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (reflects : ReflectsStrict (Option ι)) (elim : EliminatesSite a b ρ) :
    ∃ Q, P.Inserts a b ρ Q := by
  simp only [inserts_iff]
  apply realization_of_factor_two reflects _ (probe_ne_zero a b) _ (P.request_pos a b ρ)
    (wires ι) ⟨.inr true,by simp [wires]⟩
  intro k w D marked rel
  rw [← contracted_left_value a b w D P ρ marked]
  exact (P.mono (elim k w D marked rel)).trans (contracted_right_bound a b w D P lo hi)

theorem subdivision_of_elimination
    (reflects : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A],
      ReflectsStrict (Option A))
    (elim : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (x y : A),
      x ≠ y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → EliminatesSite x y t) :
    CanSubdivide := by
  intro A _ _ _ R x y h t lo hi
  have ne : x ≠ y := by rintro rfl; simp at h
  obtain ⟨Q,hQ⟩ := insert_of_elimination x y R lo hi (reflects A) (elim A x y ne t lo hi)
  exact ⟨Q,hQ.old_wire,hQ.2⟩

#print axioms contracted_left_value
#print axioms contracted_right_bound
#print axioms insert_of_elimination
#print axioms subdivision_of_elimination
end ATG.Precision.ModularPoint
