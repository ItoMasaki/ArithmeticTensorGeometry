import GeoCut

/-! Tensor powers of an identity minor and a block decomposition on
the same cut. Each copy contributes one independent symbol. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder Finset
variable {ι α β : Type} [DecidableEq ι] {A : ι → Type}
    {L : Finset ι} {X : Tensor A} [DecidableEq α] [Fintype β]

def Minor.words (m : Minor L X α) (n : ℕ) :
    Minor L (power X n) (Fin n → α) where
  row u i j := m.row (u j) i
  col u i j := m.col (u j) i
  entry u v := by
    have eq (j : Fin n) : (fun i => mix (A := Axis A n) L
        (fun i j => m.row (u j) i) (fun i j => m.col (v j) i) i j) =
        mix L (m.row (u j)) (m.col (v j)) := by
      funext i
      by_cases hi : i ∈ L <;> simp [mix,hi]
    simp only [power,eq,m.entry]
    by_cases h : u = v
    · simp [h]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

def Blocks.words (m : Blocks L X β) (n : ℕ) :
    Blocks L (power X n) (Fin n → β) where
  left x w := ∏ j, m.left (fun i => x i j) (w j)
  right x w := ∏ j, m.right (fun i => x i j) (w j)
  hl x w := by simpa using Height.prod (fun j => m.hl (fun i => x i j) (w j))
  hr x w := by simpa using Height.prod (fun j => m.hr (fun i => x i j) (w j))
  entry x y := by
    have eq (j : Fin n) : (fun i => mix L x y i j) =
        mix L (fun i => x i j) (fun i => y i j) := by
      funext i
      by_cases hi : i ∈ L <;> simp [mix,hi]
    simp only [power,eq,m.entry]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => prod_mul_distrib

#print axioms Blocks.words
end ATG.Geo
