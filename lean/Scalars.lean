import Bounds
import Mathlib.Tactic.Ring

/-!
Exact arithmetic for replaying local maps. A pair (a,b) represents a + b z,
where z² = d. For d = -1 this includes Gaussian rationals. Taking d = 0
and z = 0 embeds real rational inputs represented by pairs (a,0).
The checker only uses zero, one, addition and multiplication on pairs.
-/

namespace ATG.Replay
open LocalMaps

structure Scalar (d : ℤ) where
  re : ℚ
  im : ℚ
  deriving DecidableEq

variable {d : ℤ} {n : ℕ} {a b : Fin n → ℕ}

instance : OfNat (Scalar d) 0 := ⟨⟨0, 0⟩⟩
instance : OfNat (Scalar d) 1 := ⟨⟨1, 0⟩⟩
instance : Add (Scalar d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul (Scalar d) := ⟨fun x y =>
  ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

/-- The same finite diagonal presentation as in Label.entries, without a field instance. -/
def scalarEntries (d : ℤ) (l : Label n) : Sparse (fun i => Fin (l.dim i)) (Scalar d) :=
  (List.finRange l.size).map (fun k => (l.key k, (1 : Scalar d)))

noncomputable section
variable {K : Type} [Field K] [CharZero K]

def eval (z : K) (x : Scalar d) : K := (x.re : K) + (x.im : K) * z

omit [CharZero K] in
@[simp] theorem eval_zero (z : K) (d : ℤ) : eval z (0 : Scalar d) = 0 := by
  change ((0 : ℚ) : K) + ((0 : ℚ) : K) * z = 0
  simp

omit [CharZero K] in
@[simp] theorem eval_one (z : K) (d : ℤ) : eval z (1 : Scalar d) = 1 := by
  change ((1 : ℚ) : K) + ((0 : ℚ) : K) * z = 1
  simp

theorem eval_add (z : K) (x y : Scalar d) : eval z (x + y) = eval z x + eval z y := by
  change ((x.re + y.re : ℚ) : K) + ((x.im + y.im : ℚ) : K) * z = _
  simp only [Rat.cast_add, eval]
  ring

theorem eval_mul (z : K) (hz : z ^ 2 = (d : K)) (x y : Scalar d) :
    eval z (x * y) = eval z x * eval z y := by
  change ((x.re * y.re + d * x.im * y.im : ℚ) : K) +
    ((x.re * y.im + x.im * y.re : ℚ) : K) * z = _
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, eval, ← hz]
  ring

def liftRows (z : K) (xs : Sparse (fun i => Fin (a i)) (Scalar d)) :
    Sparse (fun i => Fin (a i)) K :=
  xs.map (fun p => (p.1, eval z p.2))

def liftMaps (z : K) (M : Maps (fun i => Fin (a i)) (fun i => Fin (b i)) (Scalar d)) :
    Maps (fun i => Fin (a i)) (fun i => Fin (b i)) K :=
  fun i j k => eval z (M i j k)

omit [CharZero K] in
theorem lift_entries (z : K) (d : ℤ) (l : Label n) :
    liftRows z (scalarEntries d l) = l.entries := by
  simp [liftRows, scalarEntries, Label.entries, Function.comp_def]

theorem eval_coeff (z : K) (xs : Sparse (fun i => Fin (a i)) (Scalar d))
    (j : Key (fun i => Fin (a i))) :
    eval z (coeff xs j) = coeff (liftRows z xs) j := by
  unfold coeff liftRows
  induction xs with
  | nil => exact eval_zero z d
  | cons p ps ih =>
    simp only [List.map, sumOver, eval_add, ih]
    split <;> simp

private theorem eval_product (z : K) (hz : z ^ 2 = (d : K))
    (f : Fin n → Scalar d) (sites : List (Fin n)) :
    eval z (productOver f sites) = productOver (fun i => eval z (f i)) sites := by
  induction sites with
  | nil => exact eval_one z d
  | cons i rest ih => rw [productOver, eval_mul z hz, ih, productOver]

/-- Exact pair arithmetic checks every coefficient after evaluation in K. -/
theorem eval_contract (z : K) (hz : z ^ 2 = (d : K))
    (M : Maps (fun i => Fin (a i)) (fun i => Fin (b i)) (Scalar d))
    (xs : Sparse (fun i => Fin (a i)) (Scalar d)) (j : Key (fun i => Fin (b i))) :
    eval z (contract (List.finRange n) M xs j) =
      contract (List.finRange n) (liftMaps z M) (liftRows z xs) j := by
  unfold contract liftRows liftMaps
  induction xs with
  | nil => exact eval_zero z d
  | cons p ps ih =>
    simp only [List.map, sumOver, eval_add, eval_mul z hz, eval_product z hz, ih]

#print axioms eval_contract
#print axioms eval_coeff
#print axioms lift_entries

end
end ATG.Replay
