import BinaryData
import IntervalData
import Geometry
import Normalization

/-!
All 255 nonzero binary tensors at the three vertices of a unit triangle.
Membership and the total length certify coverage without duplicates. A nonzero
gap in a certificate makes no assertion about the best possible bounds.
-/
noncomputable section
namespace ATG.Census

open BinaryCheck (casesFound CaseData)
open IntervalCheck (rowsFound Row)

def report : List (ℕ × ℕ) :=
  rowsFound.map (fun x => (x.bits, x.kind)) ++ casesFound.map (fun x => (x.bits, 2))

def bytes := rowsFound.map Row.bits ++ casesFound.map CaseData.bits

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coverage :
    bytes.length = 255 ∧ (List.range' 1 255).all (fun b => bytes.contains b) = true :=
  by decide +kernel

/-- The exact buckets are 0, 1 and 3/2. The other two have upper label size 3 or 4. -/
def count (kind : ℕ) := (report.filter fun p => p.2 == kind).length

set_option maxRecDepth 4096 in
theorem totals :
    count 0 = 27 ∧ count 1 = 54 ∧ count 2 = 122 ∧ count 3 = 40 ∧ count 4 = 12 ∧
    (report.filter fun p => p.2 ≤ 2).length = 203 ∧
    (report.filter fun p => 2 < p.2).length = 52 := by decide +kernel

theorem represented (b : ℕ) (nonzero : 0 < b) (fits : b < 256) :
    ∃ k, (b, k) ∈ report := by
  have hb : b ∈ List.range' 1 255 := List.mem_range'.mpr ⟨b-1, by omega, by omega⟩
  have h : b ∈ bytes := List.contains_iff_mem.mp (List.all_eq_true.mp coverage.2 b hb)
  rw [bytes, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x.kind, List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨2, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩

def low (kind : ℕ) : ℝ := if kind = 0 then 0 else if kind = 2 then 3 / 2 else 1

def high (kind : ℕ) : ℝ :=
  if 2 < kind then 3 / 2 * (Real.log kind / Real.log 2) else low kind

variable {K : Type} [Field K] [CharZero K] {F : Type} [Nonempty F]
  (P : BitFamily 3 K F) (geom : P.Δ = Geometry.unitTriangle)

include geom in
theorem certified (b k : ℕ) (h : (b, k) ∈ report) :
    low k ≤ spectralValue P.toFamily (BinaryCheck.target b) ∧
    spectralValue P.toFamily (BinaryCheck.target b) ≤ high k := by
  have tri : P.toFamily.Δ Finset.univ = 3/2 := by
    change P.Δ _ = _
    rw [geom, Geometry.unitTriangle_univ]
  have pair (i : Fin 3) : P.toFamily.Δ (Finset.univ.erase i) = 1 := by
    change P.Δ _ = _
    rw [geom]
    apply Geometry.unitTriangle_pair
    simp [Finset.card_erase_of_mem]
  rcases List.mem_append.mp h with left | right
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact IntervalCheck.bounds P.toFamily tri pair x
      (List.all_eq_true.mp IntervalCheck.replay x hx)
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp right
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [BinaryCheck.all_exact P.toFamily tri x hx]
    norm_num [low, high]

include geom in
theorem exact_value (b k : ℕ) (h : (b, k) ∈ report) (closed : k ≤ 2) :
    spectralValue P.toFamily (BinaryCheck.target b) = low k := by
  obtain ⟨lo, hi⟩ := certified P geom b k h
  rw [high, if_neg (not_lt.mpr closed)] at hi
  exact le_antisymm hi lo

#print axioms coverage
#print axioms totals
#print axioms represented
#print axioms certified
#print axioms exact_value

end ATG.Census

namespace ATG.Census

/- Negative control. Doubling one denominator halves the corresponding
image. Both images must be nonzero, so every such mutation is rejected. -/
set_option maxHeartbeats 16000000 in
theorem reject_rescaled :
    IntervalCheck.rowsFound.all (fun x =>
      !IntervalCheck.valid {x with lo0 := {x.lo0 with den := 2 * x.lo0.den}} &&
      !IntervalCheck.valid {x with up0 := {x.up0 with den := 2 * x.up0.den}}) = true ∧
    BinaryCheck.casesFound.all (fun x =>
      !BinaryCheck.valid {x with lower0 := {x.lower0 with den := 2 * x.lower0.den}} &&
      !BinaryCheck.valid {x with upper0 := {x.upper0 with den := 2 * x.upper0.den}}) = true :=
  by decide +kernel

#print axioms reject_rescaled

end ATG.Census
