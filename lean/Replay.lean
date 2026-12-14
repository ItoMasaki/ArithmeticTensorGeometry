import Scalars

/-!
Finite replay for arbitrary arity and dimensions. The checker enumerates
the whole output shape in each direction. The source and both matrices
are data. No proof term or external numerical tolerance comes from Python.
-/
noncomputable section
namespace ATG.Replay

open LocalMaps

variable {n : ℕ} {d : ℤ}

abbrev Index (a : Fin n → ℕ) := Key (fun i => Fin (a i))
abbrev Rows (d : ℤ) (a : Fin n → ℕ) := Sparse (fun i => Fin (a i)) (Scalar d)
abbrev Matrices (d : ℤ) (a b : Fin n → ℕ) :=
  Maps (fun i => Fin (a i)) (fun i => Fin (b i)) (Scalar d)

/-- Enumerate a product of finite, possibly different coordinate spaces. -/
def indices : {m : ℕ} → (a : Fin m → ℕ) → List (Index a)
  | 0, _ => [fun i => Fin.elim0 i]
  | m+1, a =>
    (List.finRange (a 0)).flatMap fun i =>
      (indices (m := m) (fun j => a j.succ)).map (fun t => Fin.cons i t)

theorem complete {a : Fin n → ℕ} (j : Index a) : j ∈ indices a := by
  induction n with
  | zero =>
    simp only [indices, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    rw [indices, List.mem_flatMap]
    refine ⟨j 0, List.mem_finRange _, List.mem_map.mpr ?_⟩
    refine ⟨fun i => j i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases <;> simp

variable {a b : Fin n → ℕ}

def same (i j : Index a) : Bool :=
  (List.finRange n).all (fun k => i k == j k)

theorem same_iff (i j : Index a) : same i j = true ↔ i = j := by
  simp only [same, List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]
  exact funext_iff.symm

def value (xs : Rows d a) (j : Index a) : Scalar d :=
  sumOver (fun p => if same j p.1 then p.2 else 0) xs

theorem value_eq (xs : Rows d a) (j : Index a) : value xs j = coeff xs j := by
  classical
  unfold value coeff
  apply congrArg (fun f => sumOver f xs)
  funext p
  by_cases h : j = p.1 <;> simp [same_iff, h]

def matchesImage (xs : Rows d a) (ys : Rows d b) (M : Matrices d a b) : Bool :=
  (indices b).all fun j => decide (contract (List.finRange n) M xs j = value ys j)

variable {K : Type} [Field K] [CharZero K]

theorem checked (z : K) (hz : z^2 = (d : K)) (xs : Rows d a) (ys : Rows d b)
    (M : Matrices d a b) (ok : matchesImage xs ys M = true) :
    Sends (⟨a, coeff (liftRows z xs)⟩ : Placed n K) ⟨b, coeff (liftRows z ys)⟩ := by
  refine ⟨liftRows z xs, liftMaps z M, rfl, ?_⟩
  funext j
  have eq := of_decide_eq_true (List.all_eq_true.mp ok j (complete j))
  rw [value_eq] at eq
  exact (eval_contract z hz M xs j).symm.trans ((congrArg (eval z) eq).trans (eval_coeff z ys j))

/-- Literal matrices carry a shape check, including every row length. -/
def block {m l : ℕ} (values : List (List (Scalar d)))
    (_shape : values.length = m ∧ (values.all fun row => row.length == l) = true) :
    Fin m → Fin l → Scalar d :=
  fun i j => (values.getD i.val []).getD j.val 0

structure Data (n : ℕ) (d : ℤ) where
  shape : Fin n → ℕ
  source : Rows d shape
  lower : Label n
  upper : Label n
  extract : Matrices d shape lower.dim
  build : Matrices d upper.dim shape

def valid (r : Data n d) : Bool :=
  matchesImage r.source (scalarEntries d r.lower) r.extract &&
    matchesImage (scalarEntries d r.upper) r.source r.build

noncomputable def target (r : Data n d) (z : K) : Placed n K :=
  ⟨r.shape, coeff (liftRows z r.source)⟩

theorem certified {F : Type} [Nonempty F] (P : Family n K F)
    (r : Data n d) (ok : valid r = true) (z : K) (hz : z^2 = (d : K)) :
    r.lower.price P.Δ ≤ spectralValue P (target r z) ∧
    spectralValue P (target r z) ≤ r.upper.price P.Δ := by
  simp only [valid, Bool.and_eq_true] at ok
  obtain ⟨hl, hu⟩ := ok
  have lo := checked z hz _ _ r.extract hl
  have hi := checked z hz _ _ r.build hu
  rw [lift_entries] at lo hi
  exact sandwich P _ ⟨r.lower, r.upper, lo, hi⟩

#print axioms complete
#print axioms checked
#print axioms certified

end ATG.Replay
