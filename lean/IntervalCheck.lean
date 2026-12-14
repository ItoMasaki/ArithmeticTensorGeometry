import BinaryCheck

/-!
Replay mixed-support certificates on the unit equilateral triangle. Inputs use
the same byte convention as BinaryCheck. A row stores a map in each direction
for each axis. All coefficient checks run over integers after clearing the
denominators, including the off-diagonal zeros of the extracted label.
-/
namespace ATG.IntervalCheck

open LocalMaps
open BinaryCheck (Mat entry every denom target)

/-- A 2×4 matrix in row-major order. Unused columns are padded with zeros. -/
structure Wide where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  den : ℕ

/-- Kind 0 (simple), 1 (pair), 2 (triple), 3 or 4 (pair to triple interval).
The omitted axis for a pair has a one-dimensional label space. -/
structure Row where
  bits : ℕ
  kind : ℕ
  omitted : ℕ
  lo0 : Mat
  lo1 : Mat
  lo2 : Mat
  up0 : Wide
  up1 : Wide
  up2 : Wide

def Wide.num (m : Wide) (i j : ℕ) : ℤ :=
  if i = 0 then
    if j = 0 then m.a else if j = 1 then m.b else if j = 2 then m.c else m.d
  else
    if j = 0 then m.e else if j = 1 then m.f else if j = 2 then m.g else m.h

def pairLabel (i : Fin 3) : Label 3 :=
  ⟨Finset.univ.erase i, 2, by fin_cases i <;> decide, by decide⟩

def lo (x : Row) : Label 3 :=
  if x.kind = 0 then ⟨Finset.univ, 1, by simp, by decide⟩
  else if x.kind = 2 then Parity.label
  else pairLabel (Fin.ofNat' 3 x.omitted)

def hi (x : Row) : Label 3 :=
  if h : 2 < x.kind then ⟨Finset.univ, x.kind, by simp, by omega⟩ else lo x

def buildDen (x : Row) : ℕ := x.up0.den * (x.up1.den * x.up2.den)

/-- Use column zero at a spectator, regardless of the summation index. -/
def buildNum (x : Row) (i j k : ℕ) : ℤ :=
  let d := hi x
  sumOver (fun z =>
    x.up0.num i (d.key z 0) * (x.up1.num j (d.key z 1) * x.up2.num k (d.key z 2)))
    (List.finRange d.size)

def labelEntry (d : Label 3) (i j k : ℕ) : ℤ :=
  sumOver (fun z => if i = (d.key z 0).val ∧ j = (d.key z 1).val ∧ k = (d.key z 2).val
    then 1 else 0) (List.finRange d.size)

def extractNum (x : Row) : ℕ → ℕ → ℕ → ℤ :=
  BinaryCheck.extractNum ⟨x.bits, x.lo0, x.lo1, x.lo2, x.lo0, x.lo1, x.lo2⟩

def valid (x : Row) : Bool :=
  let l := denom x.lo0 x.lo1 x.lo2
  decide (0 < x.bits ∧ x.bits < 256 ∧ x.kind ≤ 4 ∧ x.omitted < 3) &&
    decide (l ≠ 0) && decide (buildDen x ≠ 0) &&
    every (fun i j k => extractNum x i j k == labelEntry (lo x) i j k * l) &&
    every (fun i j k => buildNum x i j k == entry x.bits i j k * buildDen x)

noncomputable section

def lower (x : Row) : ℝ :=
  if x.kind = 0 then 0 else if x.kind = 2 then 3 / 2 else 1

def upper (x : Row) : ℝ :=
  if 2 < x.kind then 3 / 2 * (Real.log x.kind / Real.log 2) else lower x

private theorem dimBound (x : Row) (i : Fin 3) : (lo x).dim i ≤ 2 := by
  have h : (lo x).size ≤ 2 := by
    unfold lo
    split_ifs <;> simp [pairLabel, Parity.label]
  unfold Label.dim
  split <;> omega

private theorem three : List.finRange 3 = [0, 1, 2] := rfl
private theorem ne20 : (2 : Fin 3) ≠ 0 := by decide
private theorem ne21 : (2 : Fin 3) ≠ 1 := by decide

variable {K : Type} [Field K]

private theorem labelEntry_eq (d : Label 3) (j : Key (fun i => Fin (d.dim i))) :
    (labelEntry d (j 0) (j 1) (j 2) : K) = d.tensor.data j := by
  change _ = coeff (Label.entries d) j
  unfold labelEntry coeff Label.entries
  induction List.finRange d.size with
  | nil => simp [sumOver]
  | cons z zs ih =>
    simp only [List.map_cons, sumOver, Int.cast_add, ih, BinaryCheck.key_eq]
    split <;> simp

private def wideMatrix (x : Row) (i : Fin 3) (r s : ℕ) : K :=
  let m := if i = 0 then x.up0 else if i = 1 then x.up1 else x.up2
  (m.num r s : K) / m.den

variable [CharZero K]

theorem build (x : Row) (h : valid x = true) :
    Sends (hi x).tensor (target (K := K) x.bits) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  apply upper_witness (hi x) (target x.bits) (fun i j k => wideMatrix x i j k)
  funext j
  change (Fin 3 → Fin 2) at j
  calc
    _ = (buildNum x (j 0) (j 1) (j 2) : K) / buildDen x := by
      unfold reconstruct buildNum
      dsimp only
      induction List.finRange (hi x).size with
      | nil => simp [sumOver]
      | cons z zs ih =>
        simp only [sumOver, ih]
        simp [productOver, wideMatrix, buildDen, three, ne20, ne21,
          div_mul_div_comm, div_add_div_same]
    _ = _ := BinaryCheck.cast_eq h.1.1.2
      (BinaryCheck.each h.2 _ _ _ (j 0).isLt (j 1).isLt (j 2).isLt)

theorem extract (x : Row) (h : valid x = true) :
    Sends (target (K := K) x.bits) (lo x).tensor := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  apply lower_witness (target x.bits) (lo x) (BinaryCheck.rows x.bits)
    (fun i j k => BinaryCheck.matrix x.lo0 x.lo1 x.lo2 i j k) (BinaryCheck.source x.bits)
  intro j
  have lt (i : Fin 3) : (j i).val < 2 := lt_of_lt_of_le (j i).isLt (dimBound x i)
  calc
    _ = (extractNum x (j 0) (j 1) (j 2) : K) / denom x.lo0 x.lo1 x.lo2 := by
      simp [contract, extractNum, BinaryCheck.extractNum, BinaryCheck.term,
        BinaryCheck.matrix, denom, productOver, sumOver, BinaryCheck.rows, Parity.triple,
        three, ne20, ne21, div_mul_div_comm]
      simp only [← mul_div_assoc, div_add_div_same]
    _ = (labelEntry (lo x) (j 0) (j 1) (j 2) : K) :=
      BinaryCheck.cast_eq h.1.1.1.2 (BinaryCheck.each h.1.2 _ _ _ (lt 0) (lt 1) (lt 2))
    _ = _ := labelEntry_eq (lo x) j

variable {F : Type} [Nonempty F] (P : Family 3 K F)
    (tri : P.Δ Finset.univ = 3 / 2) (pair : ∀ i : Fin 3, P.Δ (Finset.univ.erase i) = 1)

include tri pair in
theorem bounds (x : Row) (h : valid x = true) :
    lower x ≤ spectralValue P (target x.bits) ∧ spectralValue P (target x.bits) ≤ upper x := by
  have l : (lo x).price P.Δ = lower x := by
    have nz : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    unfold lo lower
    split_ifs <;> simp [Label.price, pairLabel, Parity.label, tri, pair, div_self nz]
  have u : (hi x).price P.Δ = upper x := by
    unfold hi upper
    split_ifs
    · simp [Label.price, tri]
    · exact l
  rw [← l, ← u]
  exact sandwich P (target x.bits) ⟨lo x, hi x, extract x h, build x h⟩

include tri pair in
theorem exact_value (x : Row) (h : valid x = true) (closed : x.kind ≤ 2) :
    spectralValue P (target x.bits) = lower x := by
  obtain ⟨hl, hu⟩ := bounds P tri pair x h
  rw [upper, if_neg (not_lt.mpr closed)] at hu
  exact le_antisymm hu hl

#print axioms bounds
#print axioms exact_value

end
end ATG.IntervalCheck
