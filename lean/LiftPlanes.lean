import LiftRadix

/-! A single choice of rounded entries works for every contraction.
Weights may include the input tensor, signs and sums over copies. -/
noncomputable section
namespace ATG.Radix
open Finset

variable {D H m : ℕ} {ι J T : Type} [Fintype ι] [Fintype J]

def exponent (H : ℕ) (p : ι → Fin m) : ℤ :=
  ∑ i, ((H : ℤ) - ((p i).val + 1 : ℕ))

theorem exponent_bounds (H : ℕ) (p : ι → Fin m) :
    -(Fintype.card ι : ℤ) * m ≤ exponent H p ∧
      exponent H p ≤ (Fintype.card ι : ℤ) * H := by
  unfold exponent
  constructor
  · have h := sum_le_sum (s := univ) (f := fun _ : ι => -(m : ℤ))
      (g := fun i => (H : ℤ) - ((p i).val + 1 : ℕ)) (fun i _ => by dsimp; have := (p i).isLt; omega)
    simpa using h
  · have h := sum_le_sum (s := univ) (f := fun i => (H : ℤ) - ((p i).val + 1 : ℕ))
      (g := fun _ : ι => (H : ℤ)) (fun i _ => by dsimp; omega)
    simpa using h

def contract (w : J → ℤ) (idx : J → ι → T) (x : T → ℝ) : ℝ :=
  ∑ j, (w j : ℝ) * ∏ i, x (idx j i)

def plane (w : J → ℤ) (idx : J → ι → T) (a : T → Fin m → ℤ) (p : ι → Fin m) : ℤ :=
  ∑ j, w j * ∏ i, a (idx j i) (p i)

theorem plane_bound (w : J → ℤ) (idx : J → ι → T) (a : T → Fin m → ℤ)
    (ha : ∀ t i, |a t i| ≤ D) (p : ι → Fin m) :
    |plane w idx a p| ≤ (∑ j, |w j|) * (D : ℤ)^Fintype.card ι := by
  unfold plane
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_prod,← card_univ,← prod_const]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ha _ _) (abs_nonneg _)

variable [DecidableEq ι]

theorem expand (hd : 2 ≤ D) (w : J → ℤ) (idx : J → ι → T) (a : T → Fin m → ℤ) :
    contract w idx (fun t => (D : ℝ)^H * value D (a t)) =
      ∑ p : ι → Fin m, (D : ℝ)^exponent H p * (plane w idx a p : ℝ) := by
  classical
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have entry (t : T) : (D : ℝ)^H * value D (a t) =
      ∑ j, (D : ℝ)^((H : ℤ) - (j.val + 1 : ℕ)) * (a t j : ℝ) := by
    unfold value
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_sub₀ hp.ne',zpow_natCast,zpow_natCast]
    ring
  unfold contract plane
  simp only [entry,Int.cast_sum,Int.cast_mul,Int.cast_prod,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_univ_sum (κ := fun _ => Fin m) (fun _ => univ)
      (fun i k => (D : ℝ)^((H : ℤ) - (k.val+1 : ℕ)) * (a (idx j i) k : ℝ)),
      Fintype.piFinset_univ,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have combine (s : Finset ι) (e : ι → ℤ) :
      (D : ℝ)^(∑ i ∈ s, e i) = ∏ i ∈ s, (D : ℝ)^e i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,zpow_add₀ hp.ne',ih]
  rw [prod_mul_distrib, exponent,combine]
  ring

theorem rounded (hd : 2 ≤ D) (m : ℕ) (x : T → ℝ) (hx : ∀ t, |x t| ≤ (D : ℝ)^H) :
    ∃ a : T → Fin m → ℤ, (∀ t i, |a t i| ≤ D) ∧
      ∀ (w : J → ℤ) (idx : J → ι → T),
        |contract w idx x - ∑ p : ι → Fin m,
          (D : ℝ)^exponent H p * (plane w idx a p : ℝ)| ≤
          (∑ j, |(w j : ℝ)|) * (Fintype.card ι * ((D : ℝ)^H)^Fintype.card ι *
            ((D : ℝ)^m)⁻¹) := by
  choose a ha hb he using fun t => signed hd H m (x t) (hx t)
  refine ⟨a,ha,fun w idx => ?_⟩
  rw [← expand hd]
  unfold contract
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← card_univ]
  exact product_error _ _ _ (by positivity) (fun i => hx _)
    (fun i => (hb _).trans (hx _)) (fun i => by simpa [div_eq_mul_inv] using he (idx j i))

#print axioms rounded
#print axioms exponent_bounds
#print axioms plane_bound
end ATG.Radix
