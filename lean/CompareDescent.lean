import CompareCode
import CompareProjection
import ComparePower

/-! Descent of restrictions along an arbitrary field extension.
A tuple of multiplicity vectors labels one copy of the source power.
Each local map checks its own multiplicities. A distinguished site
also multiplies by the projected coefficient for the entire tuple. -/
namespace ATG.Ordinary
open ATG.ModOrder Finset
open scoped Classical

variable {ι K L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field K] [Field L] {e : K →+* L} {X Y : Raw ι K}

private theorem coded_copies (n : ℕ) (π : L → K) (f : ∀ i, X.axis i × Y.axis i → L)
    (hp : ∀ x : Key (X.tensorPow n).axis,
      (X.tensorPow n).entry x = ∑ y : Key (Y.tensorPow n).axis,
        (Y.tensorPow n).entry y * π (∏ i, ∏ j : Fin n, f i (x i j,y i j))) :
    (X.tensorPow n).Res ((Y.tensorPow n).copies
      ((i : ι) → X.axis i × Y.axis i → Fin (n+1))) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨fun i x z =>
    (if i = i₀ then π (∏ k, codeValue (f k) (z.1 k)) else 1) *
      (if code (fun j : Fin n => (x j, z.2 j)) = z.1 i then 1 else 0), fun x => ?_⟩
  rw [hp, Raw.test_copies]
  unfold Raw.test
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [code_expand (fun i j => (x i j, y i j)) f π, mul_sum]
  apply sum_congr rfl
  intro c _
  rw [prod_mul_distrib]
  simp only [prod_ite_eq', mem_univ, if_true]

/-- A single restriction over the extension descends on every tensor power,
with a polynomial number of copies independent of the extension degree. -/
theorem descent (h : (Raw.map e X).Res (Raw.map e Y)) :
    ∃ d : ℕ, ∀ n : ℕ, (X.tensorPow n).Res ((Y.tensorPow n).copies (Fin ((n+1)^d))) := by
  obtain ⟨π, f, hp⟩ := project_powers e h
  refine ⟨∑ i, Fintype.card (X.axis i × Y.axis i),fun n => ?_⟩
  have r := coded_copies (X := X) (Y := Y) n π f (hp n)
  let b := Fintype.equivFinOfCardEq (code_card (fun i => X.axis i × Y.axis i) n)
  exact r.trans ((Y.tensorPow n).copies_equiv b).1

theorem descent_cls (h : (Raw.map e X).Res (Raw.map e Y)) :
    ∃ d : ℕ, ∀ n : ℕ, cls X ^ n ≤ (↑((n+1)^d) : Classes ι K) * cls Y ^ n := by
  obtain ⟨d,hd⟩ := descent h
  refine ⟨d,fun n => ?_⟩
  have hn := cls_le.mpr (hd n)
  rwa [cls_copies, cls_pow, cls_pow, Fintype.card_fin] at hn

#print axioms descent
#print axioms descent_cls
end ATG.Ordinary
