import Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The binary XOR tensor is locally equivalent to a size-two diagonal.
Both identities are proved coefficient by coefficient in characteristic zero.
The only geometric input to the final statement is the half-perimeter of
the unit equilateral triangle.
-/

noncomputable section
namespace ATG.Parity

open LocalMaps

def label : Label 3 := ⟨Finset.univ, 2, by simp, by decide⟩

def triple (a b c : Fin 2) : Fin 3 → Fin 2 :=
  fun i => if i = 0 then a else if i = 1 then b else c

variable {K : Type} [Field K] [CharZero K]

def rows : Sparse (fun _ : Fin 3 => Fin 2) K :=
  [(triple 0 0 0, 1), (triple 0 1 1, 1), (triple 1 0 1, 1), (triple 1 1 0, 1)]

def xorTensor : Placed 3 K := ⟨fun _ => 2, coeff rows⟩

def hadamard (a b : ℕ) : K := if a = 1 ∧ b = 1 then -1 else 1

/-- The three local matrices are 2H, H/2, H/2. -/
def upper : Maps (fun i => Fin (label.dim i)) (fun _ => Fin 2) K :=
  fun i j k => (if i = 0 then 2 else 1 / 2) * hadamard j.val k.val

/-- These matrices are H/4, H, H, the inverses of the upper matrices. -/
def lower : Maps (fun _ => Fin 2) (fun i => Fin (label.dim i)) K :=
  fun i j k => (if i = 0 then 1 / 4 else 1) * hadamard j.val k.val

private theorem key_eq {d : Fin 3 → ℕ} (j k : Key (fun i => Fin (d i))) :
    j = k ↔ (j 0).val = (k 0).val ∧ (j 1).val = (k 1).val ∧ (j 2).val = (k 2).val := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨a, b, c⟩
    funext i
    apply Fin.ext
    fin_cases i
    · exact a
    · exact b
    · exact c

private theorem three : List.finRange 3 = [0, 1, 2] := rfl
private theorem two : List.finRange 2 = [0, 1] := rfl
private theorem labels : List.finRange label.size = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl

private theorem bit {n : ℕ} (a : Fin n) (h : n = 2) : a.val = 0 ∨ a.val = 1 := by omega

private theorem ne20 : (2 : Fin 3) ≠ 0 := by decide
private theorem ne21 : (2 : Fin 3) ≠ 1 := by decide

theorem build : Sends label.tensor (xorTensor (K := K)) := by
  apply upper_witness label xorTensor upper
  funext j
  change (Fin 3 → Fin 2) at j
  change _ = coeff rows j
  rcases bit (j 0) rfl with h0 | h0 <;> rcases bit (j 1) rfl with h1 | h1 <;>
    rcases bit (j 2) rfl with h2 | h2 <;>
    norm_num [reconstruct, upper, xorTensor, rows, coeff, sumOver, productOver,
      three, labels, hadamard, key_eq, triple, Label.key, label, h0, h1, h2, two, ne20, ne21]

theorem extract : Sends (xorTensor (K := K)) label.tensor := by
  apply lower_witness xorTensor label rows lower rfl
  intro j
  change _ = coeff (Label.entries label) j
  have h : ∀ i, label.dim i = 2 := by simp [label, Label.dim]
  rcases bit (j 0) (h 0) with h0 | h0 <;> rcases bit (j 1) (h 1) with h1 | h1 <;>
    rcases bit (j 2) (h 2) with h2 | h2 <;>
    norm_num [contract, lower, rows, coeff, sumOver, productOver,
      three, labels, hadamard, key_eq, triple, Label.tensor, Label.entries, Label.key,
      label, h0, h1, h2, two, ne20, ne21]

theorem exact_value {F : Type} [Nonempty F] (P : Family 3 K F)
    (normalize : P.Δ Finset.univ = 3 / 2) : spectralValue P xorTensor = 3 / 2 := by
  have pair := sandwich P xorTensor ⟨label, label, extract, build⟩
  have same : spectralValue P xorTensor = label.price P.Δ := le_antisymm pair.2 pair.1
  have nz : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [same]
  simp [label, Label.price, normalize, div_self nz]

#print axioms exact_value

end ATG.Parity
