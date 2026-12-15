import SmallDemand
import SliceThree

/-! For the three-bit triangle demand one can use a single count for
all directions. The height penalty is linear in the power and height. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo.TriangleGap Finset

theorem triangle_loss (r : Fin 3 → ℕ) (h n : ℕ)
    (budget : (∑ i, r i) * (2*h + 6*n + 1) < 64^n) :
    normalizedLoss (fun _ => 64^n) r (fun _ => h) < 1 := by
  have log : Nat.clog 2 (64^n) = 6*n := by
    rw [show 64 = (2:ℕ)^6 by decide,← pow_mul,Nat.clog_pow _ _ (by decide)]
  have small : (∑ i, codimBound (64^n) (r i) h) < 64^n := by
    rw [sum_mul] at budget
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) budget
    rw [← log]
    exact codimBound_le _ _ _
  rw [normalizedLoss,← sum_div,div_lt_one (by positivity)]
  exact_mod_cast small

theorem triangle_witness {J : Fin 3 → Type} [∀ i, Fintype (J i)] (h n : ℕ)
    (f : (i : Fin 3) → J i → Axis (target edges (fun _ => 3)).axis n i → ℚ)
    (hf : ∀ i j a, Height h (f i j a))
    (budget : (∑ i, Fintype.card (J i)) * (2*h + 6*n + 1) < 64^n) :
    ∃ v : ∀ i, Axis (target edges (fun _ => 3)).axis n i → ℤ,
      (∀ i, Ternary (v i)) ∧ (∀ i, Annihilates (f i) (v i)) ∧
      ∃ k : ℤ, k ≠ 0 ∧ intContract (power (target edges (fun _ => 3)).entries n) v = k ∧
        |k| ≤ (64^n : ℤ)^3 := by
  have loss := triangle_loss (fun i => Fintype.card (J i)) h n budget
  obtain ⟨v,small,ann,k,nz,eq,bd⟩ :=
    labels_witness edges (fun _ => 2^3) (fun _ => by norm_num) n f (fun _ => h) hf
      (by simpa only [triangle_dim] using loss)
  refine ⟨v,small,ann,k,nz,eq,?_⟩
  simpa only [triangle_dim, prod_const, card_univ,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] using bd

#print axioms triangle_loss
#print axioms triangle_witness
end ATG.Slices
