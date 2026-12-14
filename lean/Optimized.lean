import Parity

/-!
Replay the integer matrices recovered from the numerical search for 01111111.
The input and both maps are fixed independently of the optimization loss.
-/

noncomputable section
namespace ATG.Optimized

open LocalMaps
open Parity (label triple)

variable {K : Type} [Field K]

/-- All entries except 000 are one, in row-major order. -/
def rows : Sparse (fun _ : Fin 3 => Fin 2) K :=
  [(triple 0 0 1, 1), (triple 0 1 0, 1), (triple 0 1 1, 1), (triple 1 0 0, 1),
   (triple 1 0 1, 1), (triple 1 1 0, 1), (triple 1 1 1, 1)]

def target : Placed 3 K := ⟨fun _ => 2, coeff rows⟩

/-- The columns give the two CP terms, with the sign on the first axis. -/
def upper (i : Fin 3) : Matrix (Fin 2) (Fin 2) K :=
  if i = 0 then !![-1, 1; 0, 1] else !![1, 1; 0, 1]

/-- The rows give the extraction covectors. -/
def lower (i : Fin 3) : Matrix (Fin 2) (Fin 2) K :=
  if i = 0 then !![-1, 1; 0, 1] else !![1, -1; 0, 1]

private theorem dim (i : Fin 3) : label.dim i = 2 := by simp [label, Label.dim]

private theorem key_eq {d : Fin 3 → ℕ} (j k : Key (fun i => Fin (d i))) :
    j = k ↔ (j 0).val = (k 0).val ∧ (j 1).val = (k 1).val ∧ (j 2).val = (k 2).val := by
  rw [funext_iff]
  simp [Fin.forall_fin_succ, Fin.ext_iff, Fin.succ]

private theorem three : List.finRange 3 = [0, 1, 2] := rfl
private theorem labels : List.finRange label.size = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
private theorem bit {n : ℕ} (a : Fin n) (h : n = 2) :
    a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ := by subst n; fin_cases a <;> decide

theorem build : Sends label.tensor (target (K := K)) := by
  apply upper_witness label target (fun i j k => upper i j (Fin.cast (dim i) k))
  funext j
  change (Fin 3 → Fin 2) at j
  change _ = coeff rows j
  rcases bit (j 0) rfl with h0 | h0 <;> rcases bit (j 1) rfl with h1 | h1 <;>
    rcases bit (j 2) rfl with h2 | h2 <;>
    norm_num [reconstruct, upper, target, rows, coeff, sumOver, productOver,
      three, labels, key_eq, triple, Label.key, label, Fin.cast, h0, h1, h2,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem extract : Sends (target (K := K)) label.tensor := by
  apply lower_witness target label rows (fun i j k => lower i (Fin.cast (dim i) j) k) rfl
  intro j
  change _ = coeff (Label.entries label) j
  rcases bit (j 0) (dim 0) with h0 | h0 <;> rcases bit (j 1) (dim 1) with h1 | h1 <;>
    rcases bit (j 2) (dim 2) with h2 | h2 <;>
    norm_num [contract, lower, rows, coeff, sumOver, productOver, three, labels, key_eq,
      triple, Label.entries, Label.key, label, Fin.cast, h0, h1, h2,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem exact_value {F : Type} [Nonempty F] (P : Family 3 K F)
    (normalize : P.Δ Finset.univ = 3 / 2) : spectralValue P target = 3 / 2 := by
  have pair := sandwich P target ⟨label, label, extract, build⟩
  have same : spectralValue P target = label.price P.Δ := le_antisymm pair.2 pair.1
  have nz : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [same]
  simp [label, Label.price, normalize, div_self nz]

#print axioms exact_value

end ATG.Optimized
