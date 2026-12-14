import Frobenius

/-! Independent signed permutations on the legs of a real tensor.
Each entry of the Gram matrix is averaged over a finite product sample space.
-/
noncomputable section
namespace ATG.Signed
open Finset ATG.Dyadic

abbrev Word {ι : Type} (X : ι → Type) := ∀ i, X i
abbrev Draw {ι : Type} (X : ι → Type) :=
  (∀ i, Equiv.Perm (X i)) × (∀ i, X i → Bool)

variable {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]

def sign (s : Draw X) (x : Word X) : ℝ :=
  ∏ i, if s.2 i (x i) then (-1 : ℝ) else 1

def perm (s : Draw X) : Equiv.Perm (Word X) :=
  Equiv.piCongrRight s.1

def twist (A : Matrix m (Word X) ℝ) (s : Draw X) : Matrix m (Word X) ℝ :=
  Matrix.of fun i x => sign s x * A i (perm s x)

omit [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] in
theorem sign_sq (s : Draw X) (x : Word X) : (sign s x)^2 = 1 := by
  rw [sign, ← prod_pow]
  apply prod_eq_one
  intro i _
  split <;> norm_num

-- Pair draws by flipping one sign on a leg distinguishing the two words.
private def flip (k : ι) (a : X k) (s : Draw X) : Draw X :=
  (s.1, fun i b =>
    if (⟨i,b⟩ : Sigma X) = ⟨k,a⟩ then !(s.2 i b) else s.2 i b)

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem flip_inv (k : ι) (a : X k) : Function.Involutive (flip k a) := by
  intro s
  refine Prod.ext rfl ?_
  funext i b
  simp only [flip]
  split <;> simp

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem flip_sign (k : ι) (a : X k) (s : Draw X) (x : Word X) :
    sign (flip k a s) x = if x k = a then -sign s x else sign s x := by
  let f := fun (r : Draw X) (i : ι) => if r.2 i (x i) then (-1 : ℝ) else 1
  have same : ∏ i ∈ univ.erase k, f (flip k a s) i = ∏ i ∈ univ.erase k, f s i := by
    apply prod_congr rfl
    intro i hi
    simp [f, flip, Sigma.mk.inj_iff, (mem_erase.mp hi).1]
  change (∏ i, f (flip k a s) i) = if x k = a then -(∏ i, f s i) else ∏ i, f s i
  rw [← mul_prod_erase univ (f (flip k a s)) (mem_univ k),
    ← mul_prod_erase univ (f s) (mem_univ k), same]
  by_cases h : x k = a
  · subst a
    cases hx : s.2 k (x k) <;> simp [f, flip, hx]
  · simp [f, flip, Sigma.mk.inj_iff, h]

omit [∀ i, Nonempty (X i)] in
theorem off_diag (A : Matrix m (Word X) ℝ) (x y : Word X) (h : x ≠ y) :
    (∑ s : Draw X, ∑ i, twist A s i x * twist A s i y) = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  let f := fun s : Draw X => ∑ i, twist A s i x * twist A s i y
  have cancel : ∑ s, f s = ∑ s, -f s := by
    apply Fintype.sum_equiv ((flip_inv k (x k)).toPerm _)
    intro s
    change f s = -f (flip k (x k) s)
    unfold f
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [twist, Matrix.of_apply, flip_sign, if_true, if_neg (Ne.symm hk)]
    rw [show perm (flip k (x k) s) = perm s from rfl]
    ring
  rw [sum_neg_distrib] at cancel
  change ∑ s, f s = 0
  linarith

-- Coordinatewise transpositions make all averaged diagonal entries equal.
private def swap (x y : Word X) (s : Draw X) : Draw X :=
  (fun i => (Equiv.swap (x i) (y i)).trans (s.1 i), s.2)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
private theorem swap_inv (x y : Word X) : Function.Involutive (swap x y) := by
  intro s
  refine Prod.ext ?_ rfl
  funext i
  ext a
  simp [swap]

omit [∀ i, Nonempty (X i)] in
private theorem same_diag (A : Matrix m (Word X) ℝ) (x y : Word X) :
    (∑ s : Draw X, ∑ i, (twist A s i x)^2) =
    (∑ s : Draw X, ∑ i, (twist A s i y)^2) := by
  apply Fintype.sum_equiv ((swap_inv x y).toPerm _)
  intro s
  change (∑ i, (twist A s i x)^2) = ∑ i, (twist A (swap x y s) i y)^2
  have hp : perm (swap x y s) y = perm s x := by
    funext i
    change s.1 i (Equiv.swap (x i) (y i) (y i)) = s.1 i (x i)
    rw [Equiv.swap_apply_right]
  simp only [twist, Matrix.of_apply, mul_pow, sign_sq, hp]

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
theorem energy_twist (A : Matrix m (Word X) ℝ) (s : Draw X) :
    energy (twist A s) = energy A := by
  unfold energy
  exact Fintype.sum_equiv (perm s) _ _ fun x => by
    simp only [twist, Matrix.of_apply, mul_pow, sign_sq, one_mul]

/-- Averaging only on the input legs suffices, for any finite output set. -/
theorem gram_mean (A : Matrix m (Word X) ℝ) (x y : Word X) :
    (∑ s : Draw X, ∑ i, twist A s i x * twist A s i y) / (Fintype.card (Draw X) : ℝ) =
    if x = y then energy A / (Fintype.card (Word X) : ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    have hd : (0:ℝ) < Fintype.card (Draw X) := by exact_mod_cast Fintype.card_pos
    have hw : (0:ℝ) < Fintype.card (Word X) := by exact_mod_cast Fintype.card_pos
    simp only [if_true, ← sq]
    rw [div_eq_div_iff hd.ne' hw.ne', mul_comm, mul_comm (energy A)]
    calc
      _ = ∑ z : Word X, ∑ s : Draw X, ∑ i, (twist A s i z)^2 := by
        simp_rw [← same_diag A x]
        simp
      _ = ∑ s : Draw X, energy (twist A s) := by rw [sum_comm]; rfl
      _ = _ := by simp [energy_twist]
  · simp only [if_neg h, off_diag A x y h, zero_div]

#print axioms gram_mean

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y : κ → Type}
  [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

/-- Use independent leg relabelings at both ends of the local matrix. -/
def twistBoth (A : Matrix (Word Y) (Word X) ℝ) (s : Draw X × Draw Y) :
    Matrix (Word Y) (Word X) ℝ :=
  Matrix.of fun i x => sign s.2 i * twist A s.1 (perm s.2 i) x

omit [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Nonempty (X i)] [∀ i, DecidableEq (Y i)] in
theorem output_invariance (A : Matrix (Word Y) (Word X) ℝ) (s : Draw X × Draw Y)
    (x y : Word X) :
    (∑ i, twistBoth A s i x * twistBoth A s i y) =
    (∑ i, twist A s.1 i x * twist A s.1 i y) := by
  apply Fintype.sum_equiv (perm s.2)
  intro i
  simp only [twistBoth, Matrix.of_apply, mul_mul_mul_comm (sign s.2 i) _ (sign s.2 i),
    ← sq, sign_sq, one_mul]

/-- The Gram matrix averaged over independent signed permutations on
all legs equals the squared Frobenius norm per input word times identity. -/
theorem gram_mean_both (A : Matrix (Word Y) (Word X) ℝ) (x y : Word X) :
    (∑ s : Draw X × Draw Y, ∑ i, twistBoth A s i x * twistBoth A s i y) /
      (Fintype.card (Draw X × Draw Y) : ℝ) =
    if x = y then energy A / (Fintype.card (Word X) : ℝ) else 0 := by
  have hy : (0:ℝ) < Fintype.card (Draw Y) := by exact_mod_cast Fintype.card_pos
  rw [← gram_mean A x y, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [output_invariance, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm (Fintype.card (Draw X) : ℝ), mul_div_mul_left _ _ hy.ne']

#print axioms gram_mean_both
end ATG.Signed
