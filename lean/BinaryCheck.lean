import Parity

/-!
Independent replay for three binary axes. The checker clears denominators and
uses only integers. No residual or other numerical output enters these checks.
-/
namespace ATG.BinaryCheck

/-- A 2×2 matrix in row-major order with a common denominator. -/
structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  den : ℕ

structure CaseData where
  bits : ℕ
  lower0 : Mat
  lower1 : Mat
  lower2 : Mat
  upper0 : Mat
  upper1 : Mat
  upper2 : Mat

/-- The most significant bit is entry 000, the least significant is 111. -/
def entry (bits i j k : ℕ) : ℤ :=
  if bits.testBit (7 - (4*i + 2*j + k)) then 1 else 0

def Mat.num (m : Mat) (i j : ℕ) : ℤ :=
  if i = 0 then (if j = 0 then m.a else m.b) else (if j = 0 then m.c else m.d)

def denom (a b c : Mat) : ℕ := a.den * (b.den * c.den)

def term (a b c : Mat) (i j k u v w : ℕ) : ℤ :=
  a.num i u * (b.num j v * c.num k w)

def buildNum (x : CaseData) (i j k : ℕ) : ℤ :=
  let f := term x.upper0 x.upper1 x.upper2 i j k
  f 0 0 0 + f 1 1 1

def extractNum (x : CaseData) (i j k : ℕ) : ℤ :=
  let f := fun u v w => entry x.bits u v w * term x.lower0 x.lower1 x.lower2 i j k u v w
  f 0 0 0 + (f 0 0 1 + (f 0 1 0 + (f 0 1 1 + (f 1 0 0 + (f 1 0 1 + (f 1 1 0 + f 1 1 1))))))

def diagonal (i j k : ℕ) : ℤ := if i = j ∧ j = k then 1 else 0

def every (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  p 0 0 0 && p 0 0 1 && p 0 1 0 && p 0 1 1 && p 1 0 0 && p 1 0 1 && p 1 1 0 && p 1 1 1

def valid (x : CaseData) : Bool :=
  let l := denom x.lower0 x.lower1 x.lower2
  let u := denom x.upper0 x.upper1 x.upper2
  decide (x.bits < 256) && decide (l ≠ 0) && decide (u ≠ 0) &&
    every (fun i j k => extractNum x i j k == diagonal i j k * l) &&
    every (fun i j k => buildNum x i j k == entry x.bits i j k * u)

noncomputable section
open LocalMaps
open Parity (label triple)

private theorem each {p : ℕ → ℕ → ℕ → Bool} (h : every p = true)
    (i j k : ℕ) (hi : i < 2) (hj : j < 2) (hk : k < 2) : p i j k = true := by
  simp only [every, Bool.and_eq_true] at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> tauto

private theorem key_eq {d : Fin 3 → ℕ} (j k : Key (fun i => Fin (d i))) :
    j = k ↔ (j 0).val = (k 0).val ∧ (j 1).val = (k 1).val ∧ (j 2).val = (k 2).val := by
  rw [funext_iff]
  simp [Fin.forall_fin_succ, Fin.ext_iff, Fin.succ]

private theorem bit {n : ℕ} (a : Fin n) (h : n = 2) : a.val = 0 ∨ a.val = 1 := by omega
private theorem three : List.finRange 3 = [0, 1, 2] := rfl
private theorem two : List.finRange 2 = [0, 1] := rfl
private theorem dim (i : Fin 3) : label.dim i = 2 := by simp [label, Label.dim]
private theorem ne20 : (2 : Fin 3) ≠ 0 := by decide
private theorem ne21 : (2 : Fin 3) ≠ 1 := by decide

variable {K : Type} [Field K]

def target (bits : ℕ) : Placed 3 K :=
  ⟨fun _ => 2, fun j => (entry bits (j 0) (j 1) (j 2) : K)⟩

private def rows (bits : ℕ) : Sparse (fun _ : Fin 3 => Fin 2) K :=
  let t := fun i j k => (triple i j k, (entry bits i j k : K))
  [t 0 0 0, t 0 0 1, t 0 1 0, t 0 1 1, t 1 0 0, t 1 0 1, t 1 1 0, t 1 1 1]

private theorem source (bits : ℕ) : coeff (rows (K := K) bits) = (target bits).data := by
  funext j
  change (Fin 3 → Fin 2) at j
  rcases bit (j 0) rfl with h0 | h0 <;> rcases bit (j 1) rfl with h1 | h1 <;>
    rcases bit (j 2) rfl with h2 | h2 <;>
    simp [target, rows, coeff, sumOver, key_eq, triple, h0, h1, h2, ne20, ne21]

private def matrix (a b c : Mat) (i : Fin 3) (r s : ℕ) : K :=
  let m := if i = 0 then a else if i = 1 then b else c
  (m.num r s : K) / m.den

variable [CharZero K]

private theorem cast_eq {m n : ℤ} {d : ℕ} (hd : d ≠ 0) (h : (m == n * d) = true) :
    (m : K) / d = (n : K) := by
  rw [beq_iff_eq.mp h, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hd)]

theorem build (x : CaseData) (h : valid x = true) :
    Sends label.tensor (target (K := K) x.bits) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  apply upper_witness label (target x.bits) (fun i j k => matrix x.upper0 x.upper1 x.upper2 i j k)
  funext j
  change (Fin 3 → Fin 2) at j
  calc
    _ = (buildNum x (j 0) (j 1) (j 2) : K) / denom x.upper0 x.upper1 x.upper2 := by
      simp [reconstruct, buildNum, term, matrix, denom, productOver, sumOver, three,
        two, Label.key, label, ne20, ne21, div_mul_div_comm, div_add_div_same]
    _ = _ := cast_eq h.1.1.2 (each h.2 _ _ _ (j 0).isLt (j 1).isLt (j 2).isLt)

theorem extract (x : CaseData) (h : valid x = true) :
    Sends (target (K := K) x.bits) label.tensor := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  apply lower_witness (target x.bits) label (rows x.bits)
    (fun i j k => matrix x.lower0 x.lower1 x.lower2 i j k) (source x.bits)
  intro j
  have lt (i : Fin 3) : (j i).val < 2 := (j i).isLt.trans_eq (dim i)
  calc
    _ = (extractNum x (j 0) (j 1) (j 2) : K) / denom x.lower0 x.lower1 x.lower2 := by
      simp [contract, extractNum, term, matrix, denom, productOver, sumOver, rows, triple,
        three, ne20, ne21, div_mul_div_comm]
      simp only [← mul_div_assoc, div_add_div_same]
    _ = (diagonal (j 0) (j 1) (j 2) : K) :=
      cast_eq h.1.1.1.2 (each h.1.2 _ _ _ (lt 0) (lt 1) (lt 2))
    _ = _ := by
      change _ = coeff (Label.entries label) j
      rcases bit (j 0) (dim 0) with h0 | h0 <;> rcases bit (j 1) (dim 1) with h1 | h1 <;>
        rcases bit (j 2) (dim 2) with h2 | h2 <;>
        simp [diagonal, Label.entries, Label.key, label, two, coeff, key_eq, sumOver, h0, h1, h2]

theorem exact_value {F : Type} [Nonempty F] (P : Family 3 K F)
    (normalize : P.Δ Finset.univ = 3 / 2) (x : CaseData) (h : valid x = true) :
    spectralValue P (target x.bits) = 3 / 2 := by
  have pair := sandwich P (target x.bits) ⟨label, label, extract x h, build x h⟩
  have same : spectralValue P (target x.bits) = label.price P.Δ := le_antisymm pair.2 pair.1
  have nz : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [same]
  simp [label, Label.price, normalize, div_self nz]

#print axioms exact_value

end
end ATG.BinaryCheck
