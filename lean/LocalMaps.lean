import Std

/-!
Finite local-map certificates for tensors. A sparse presentation is a sum
of weighted basis tensors. Repeated coordinates contribute additively.
The list of sites fixes the order of tensor factors. In applications it
enumerates every site once, and the scalar operations are those of a field.
-/

namespace ATG.LocalMaps

noncomputable section

open Classical

variable {S K : Type} {A B C : S → Type}

abbrev Key (A : S → Type) := (i : S) → A i
abbrev Tensor (A : S → Type) (K : Type) := Key A → K
abbrev Sparse (A : S → Type) (K : Type) := List (Key A × K)
abbrev Maps (A B : S → Type) (K : Type) := (i : S) → B i → A i → K

variable [OfNat K 0] [OfNat K 1] [Add K] [Mul K]

/-- Scalar identities for contracting diagonals and selecting coordinates. -/
structure Laws (K : Type) [OfNat K 0] [OfNat K 1] [Mul K] : Prop where
  one_mul : ∀ x : K, 1 * x = x
  mul_one : ∀ x : K, x * 1 = x
  zero_mul : ∀ x : K, 0 * x = 0
  mul_zero : ∀ x : K, x * 0 = 0

def sumOver {X : Type} (f : X → K) : List X → K
  | [] => 0
  | x :: xs => f x + sumOver f xs

def productOver (f : S → K) : List S → K
  | [] => 1
  | i :: rest => f i * productOver f rest

def coeff (xs : Sparse A K) : Tensor A K :=
  fun k => sumOver (fun p => if k = p.1 then p.2 else 0) xs

/-- Apply one matrix at each site, summing over weighted source coordinates. -/
def contract (sites : List S) (M : Maps A B K) (xs : Sparse A K) : Tensor B K :=
  fun j => sumOver (fun p =>
    p.2 * productOver (fun i => M i (j i) (p.1 i)) sites) xs

/-- The source T maps to the output U. This is U ≤ T in the paper. -/
def Restriction (sites : List S) (T : Tensor A K) (U : Tensor B K) : Prop :=
  ∃ (xs : Sparse A K) (M : Maps A B K), coeff xs = T ∧ contract sites M xs = U

/-- Pointwise checks of the input and transformed coefficients give a witness. -/
theorem maps_restriction (sites : List S) (T : Tensor A K) (U : Tensor B K)
    (xs : Sparse A K) (M : Maps A B K)
    (source : ∀ i, coeff xs i = T i)
    (check : ∀ j, contract sites M xs j = U j) :
    Restriction sites T U :=
  ⟨xs, M, funext source, funext check⟩

def diagonalEntries (S K : Type) [OfNat K 1] (r : Nat) :
    Sparse (fun _ : S => Fin r) K :=
  (List.finRange r).map (fun k => (fun _ => k, 1))

def diagonal (r : Nat) : Tensor (fun _ : S => Fin r) K :=
  coeff (diagonalEntries S K r)

def cpSum (sites : List S) {r : Nat} (M : Maps (fun _ : S => Fin r) B K) :
    Tensor B K :=
  fun j => sumOver (fun k => productOver (fun i => M i (j i) k) sites) (List.finRange r)

/-- Each column of the local matrices contributes one rank-one term. -/
theorem contract_diagonal (laws : Laws K) (sites : List S) {r : Nat}
    (M : Maps (fun _ : S => Fin r) B K) :
    contract sites M (diagonalEntries S K r) = cpSum sites M := by
  funext j
  unfold contract diagonalEntries cpSum
  induction List.finRange r with
  | nil => rfl
  | cons k ks ih => simp only [List.map, sumOver, laws.one_mul, ih]

theorem cp_restriction (laws : Laws K) (sites : List S) {r : Nat}
    (M : Maps (fun _ : S => Fin r) B K) (T : Tensor B K)
    (reconstruct : cpSum sites M = T) :
    Restriction sites (diagonal r) T :=
  ⟨diagonalEntries S K r, M, rfl, (contract_diagonal laws sites M).trans reconstruct⟩

def pull (s : (i : S) → B i → A i) (j : Key B) : Key A :=
  fun i => s i (j i)

def scaledSelection (s : (i : S) → B i → A i) (w : (i : S) → B i → K) :
    Maps A B K :=
  fun i j k => if s i j = k then w i j else 0

def selection (s : (i : S) → B i → A i) : Maps A B K :=
  scaledSelection s (fun _ _ => 1)

omit [Add K] in
private theorem ones (laws : Laws K) (f : S → K) (h : ∀ i, f i = 1)
    (sites : List S) : productOver f sites = 1 := by
  induction sites with
  | nil => rfl
  | cons i rest ih => rw [productOver, h i, ih, laws.one_mul]

omit [Add K] in
private theorem zeroFactor (laws : Laws K) (f : S → K) (i : S) (h : f i = 0)
    (sites : List S) (hi : i ∈ sites) : productOver f sites = 0 := by
  induction sites with
  | nil => cases hi
  | cons x rest ih =>
    rw [productOver]
    rcases List.mem_cons.mp hi with hx | hr
    · subst x
      rw [h, laws.zero_mul]
    · rw [ih hr, laws.mul_zero]

omit [Add K] in
private theorem scaled_term (laws : Laws K) (sites : List S)
    (cover : ∀ i, i ∈ sites) (s : (i : S) → B i → A i)
    (w : (i : S) → B i → K) (p : Key A × K) (j : Key B) :
    p.2 * productOver (fun i => scaledSelection s w i (j i) (p.1 i)) sites =
      (if pull s j = p.1 then p.2 else 0) * productOver (fun i => w i (j i)) sites := by
  let f : S → K := fun i => scaledSelection s w i (j i) (p.1 i)
  change p.2 * productOver f sites = _
  by_cases same : pull s j = p.1
  · have he : f = (fun i => w i (j i)) := funext (fun i => if_pos (congrFun same i))
    rw [if_pos same, he]
  · have diff : ∃ i, s i (j i) ≠ p.1 i := by
      apply Classical.byContradiction
      intro h
      apply same
      funext i
      exact Classical.byContradiction (fun hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := diff
    have h : f i = 0 := if_neg hi
    rw [if_neg same, zeroFactor laws f i h sites (cover i), laws.mul_zero, laws.zero_mul]

/-- A one-hot row at every site selects precisely the requested coordinate. -/
theorem contract_selection (laws : Laws K) (sites : List S)
    (cover : ∀ i, i ∈ sites) (s : (i : S) → B i → A i)
    (xs : Sparse A K) (j : Key B) :
    contract sites (selection s) xs j = coeff xs (pull s j) := by
  unfold contract coeff selection
  apply congrArg (fun f : Key A × K → K => sumOver f xs)
  funext p
  rw [scaled_term laws sites cover s (fun _ _ => 1) p j,
      ones laws (fun _ => 1) (fun _ => rfl) sites, laws.mul_one]

/-- Allow a different scale factor in each selected row. -/
theorem contract_scaled_selection (laws : Laws K)
    (dist : ∀ a b c : K, (a + b) * c = a*c + b*c)
    (sites : List S) (cover : ∀ i, i ∈ sites) (s : (i : S) → B i → A i)
    (w : (i : S) → B i → K) (xs : Sparse A K) (j : Key B) :
    contract sites (scaledSelection s w) xs j =
      coeff xs (pull s j) * productOver (fun i => w i (j i)) sites := by
  unfold contract coeff
  induction xs with
  | nil => exact (laws.zero_mul _).symm
  | cons p rest ih =>
    rw [sumOver, sumOver, dist, ih, scaled_term laws sites cover s w p j]

/-- A scaled subarray, including a diagonal normalized by row weights. -/
theorem scaled_selection_restriction (laws : Laws K)
    (dist : ∀ a b c : K, (a + b) * c = a*c + b*c)
    (sites : List S) (cover : ∀ i, i ∈ sites) (s : (i : S) → B i → A i)
    (w : (i : S) → B i → K) (xs : Sparse A K) (U : Tensor B K)
    (check : ∀ j, coeff xs (pull s j) * productOver (fun i => w i (j i)) sites = U j) :
    Restriction sites (coeff xs) U := by
  refine ⟨xs, scaledSelection s w, rfl, ?_⟩
  funext j
  exact (contract_scaled_selection laws dist sites cover s w xs j).trans (check j)

/-- A successful coordinate-subarray check is a local linear restriction. -/
theorem selection_restriction (laws : Laws K) (sites : List S)
    (cover : ∀ i, i ∈ sites) (s : (i : S) → B i → A i)
    (xs : Sparse A K) (U : Tensor B K)
    (check : ∀ j, coeff xs (pull s j) = U j) :
    Restriction sites (coeff xs) U := by
  refine ⟨xs, selection s, rfl, ?_⟩
  funext j
  exact (contract_selection laws sites cover s xs j).trans (check j)

/-- A diagonal found inside a tensor gives the lower restriction witness. -/
theorem diagonal_restriction (laws : Laws K) (sites : List S)
    (cover : ∀ i, i ∈ sites) {q : Nat} (s : (i : S) → Fin q → A i)
    (xs : Sparse A K)
    (check : ∀ j, coeff xs (fun i => s i (j i)) = diagonal q j) :
    Restriction sites (coeff xs) (diagonal q) :=
  selection_restriction laws sites cover s xs (diagonal q) check

/-- Composition with a coordinate selection amounts to taking matrix rows. -/
theorem selection_after_restriction (sites : List S) {T : Tensor A K}
    {U : Tensor B K} (h : Restriction sites T U) (s : (i : S) → C i → B i) :
    Restriction sites T (fun j => U (pull s j)) := by
  obtain ⟨xs, M, hx, hm⟩ := h
  subst U
  exact ⟨xs, fun i j k => M i (s i j) k, hx, rfl⟩

end

end ATG.LocalMaps
