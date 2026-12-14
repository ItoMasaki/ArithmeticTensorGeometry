import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LocalMaps

/-!
Soundness of the two-sided search for a fixed placement and a nonzero target.
We parameterize by the nonempty family of compatible functionals of the paper.
The proof uses only restriction monotonicity and the value on a shared index.
It does not assume that a maximizing functional exists.
-/

noncomputable section
namespace ATG
open LocalMaps

variable {n : ℕ} {K : Type} [Field K]

/-- One finite coordinate space at each of n sites. -/
structure Placed (n : ℕ) (K : Type) where
  dim : Fin n → ℕ
  data : Tensor (fun i => Fin (dim i)) K

def Sends (source target : Placed n K) : Prop :=
  Restriction (List.finRange n) source.data target.data

/-- A common label of positive size on a nonempty subset of sites. -/
structure Label (n : ℕ) where
  support : Finset (Fin n)
  size : ℕ
  nonempty : support.Nonempty
  positive : 0 < size

def Label.dim (d : Label n) (i : Fin n) : ℕ :=
  if i ∈ d.support then d.size else 1

def Label.key (d : Label n) (k : Fin d.size) (i : Fin n) : Fin (d.dim i) :=
  if h : i ∈ d.support then ⟨k.val, by simp [Label.dim, h]⟩
  else ⟨0, by simp [Label.dim, h]⟩

def Label.entries (d : Label n) : Sparse (fun i => Fin (d.dim i)) K :=
  (List.finRange d.size).map (fun k => (d.key k, (1 : K)))

def Label.tensor (d : Label n) : Placed n K :=
  ⟨d.dim, coeff d.entries⟩

/-- Δ is half the perimeter of a support's convex hull, supplied as a parameter. -/
def Label.price (d : Label n) (Δ : Finset (Fin n) → ℝ) : ℝ :=
  Δ d.support * (Real.log d.size / Real.log 2)

/-- Column k is used at active sites. Every other site uses its sole column. -/
def reconstruct (d : Label n) (T : Placed n K)
    (M : Maps (fun i => Fin (d.dim i)) (fun i => Fin (T.dim i)) K) :
    Tensor (fun i => Fin (T.dim i)) K :=
  fun j => sumOver (fun k => productOver
    (fun i => M i (j i) (d.key k i)) (List.finRange n)) (List.finRange d.size)

/-- A CP sum with shared spectator vectors is an image of the partial diagonal. -/
theorem upper_witness (d : Label n) (T : Placed n K)
    (M : Maps (fun i => Fin (d.dim i)) (fun i => Fin (T.dim i)) K)
    (checked : reconstruct d T M = T.data) :
    Sends d.tensor T := by
  refine ⟨d.entries, M, rfl, ?_⟩
  refine Eq.trans ?_ checked
  funext j
  unfold contract Label.entries reconstruct
  induction List.finRange d.size with
  | nil => rfl
  | cons k ks ih => simp only [List.map, sumOver, one_mul, ih]

/-- Check the *entire* transformed tensor, including every off-diagonal zero. -/
theorem lower_witness (T : Placed n K) (d : Label n)
    (xs : Sparse (fun i => Fin (T.dim i)) K)
    (M : Maps (fun i => Fin (T.dim i)) (fun i => Fin (d.dim i)) K)
    (source : coeff xs = T.data)
    (checked : ∀ j, contract (List.finRange n) M xs j = d.tensor.data j) :
    Sends T d.tensor :=
  ⟨xs, M, source, funext checked⟩

/-- Only the nonzero part of each spectral functional is needed. Its value
at zero may be extended by 0 here, since the lower witness excludes zero. -/
structure Family (n : ℕ) (K : Type) [Field K] (F : Type) where
  Δ : Finset (Fin n) → ℝ
  H : F → Placed n K → ℝ
  mono : ∀ f X Y, Sends X Y → H f Y ≤ H f X
  diagonal : ∀ f d, H f (Label.tensor d) = d.price Δ

variable {F : Type} [Nonempty F] (P : Family n K F) (T : Placed n K)

def spectralValue : ℝ := ⨆ f, P.H f T

structure Certificate (T : Placed n K) where
  lower : Label n
  upper : Label n
  extract : Sends T lower.tensor
  build : Sends upper.tensor T

/-- The endpoints can have different supports and dimensions. -/
theorem sandwich (c : Certificate T) :
    c.lower.price P.Δ ≤ spectralValue P T ∧ spectralValue P T ≤ c.upper.price P.Δ := by
  have lo (f : F) : c.lower.price P.Δ ≤ P.H f T := by
    rw [← P.diagonal f]
    exact P.mono f _ _ c.extract
  have hi (f : F) : P.H f T ≤ c.upper.price P.Δ := by
    rw [← P.diagonal f]
    exact P.mono f _ _ c.build
  have bounded : BddAbove (Set.range (fun f => P.H f T)) := by
    refine ⟨c.upper.price P.Δ, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact hi f
  obtain ⟨f⟩ := ‹Nonempty F›
  exact ⟨(lo f).trans (le_ciSup bounded f), ciSup_le hi⟩

def tighten (current : ℝ × ℝ) (c : Certificate T) : ℝ × ℝ :=
  (max current.1 (c.lower.price P.Δ), min current.2 (c.upper.price P.Δ))

/-- Every finite prefix is sound, even when a search budget interrupts enumeration. -/
theorem prefix_sound (rest : List (Certificate T)) (interval : ℝ × ℝ)
    (start : interval.1 ≤ spectralValue P T ∧ spectralValue P T ≤ interval.2) :
    (rest.foldl (tighten P T) interval).1 ≤ spectralValue P T ∧
    spectralValue P T ≤ (rest.foldl (tighten P T) interval).2 := by
  induction rest generalizing interval with
  | nil => exact start
  | cons c tail ih =>
    obtain ⟨lo, hi⟩ := sandwich P T c
    exact ih _ ⟨max_le start.1 lo, le_min start.2 hi⟩

def search (seed : Certificate T) (rest : List (Certificate T)) : ℝ × ℝ :=
  rest.foldl (tighten P T) (seed.lower.price P.Δ, seed.upper.price P.Δ)

theorem search_sound (seed : Certificate T) (rest : List (Certificate T)) :
    (search P T seed rest).1 ≤ spectralValue P T ∧
    spectralValue P T ≤ (search P T seed rest).2 :=
  prefix_sound P T rest _ (sandwich P T seed)

/-- An exact endpoint equality suffices. Numerical closeness is not used. -/
theorem exact_when_closed (seed : Certificate T) (rest : List (Certificate T))
    (closed : (search P T seed rest).1 = (search P T seed rest).2) :
    spectralValue P T = (search P T seed rest).1 := by
  obtain ⟨lo, hi⟩ := search_sound P T seed rest
  exact le_antisymm (hi.trans_eq closed.symm) lo

#print axioms ATG.LocalMaps.cp_restriction
#print axioms ATG.LocalMaps.scaled_selection_restriction
#print axioms ATG.LocalMaps.selection_after_restriction
#print axioms upper_witness
#print axioms lower_witness
#print axioms sandwich
#print axioms search_sound
#print axioms exact_when_closed

end ATG
