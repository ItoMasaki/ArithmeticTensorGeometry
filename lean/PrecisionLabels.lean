import ModTrans

/-! Actual shared-label tensors. At a site each incident label supplies a
local coordinate. Equality is required only across sites sharing the same
label. Distinct labels may have identical supports. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset Real

def bits (a : ℕ) : ℝ := log (a:ℝ) / log 2

theorem bits_nonneg (a : ℕ) (ha : 0 < a) : 0 ≤ bits a :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha.ne'))
    (log_pos (by norm_num)).le

variable {I ι : Type}

abbrev Readings (S : I → Finset ι) (d : I → ℕ) (i : ι) :=
  (p : I) → i ∈ S p → Fin (d p)

def Agree (S : I → Finset ι) (d : I → ℕ) (x : Key (Readings S d)) : Prop :=
  ∀ (p : I) (i j : ι) (hi : i ∈ S p) (hj : j ∈ S p), x i p hi = x j p hj

variable [Fintype I] [DecidableEq I] [DecidableEq ι]

open scoped Classical in
def labels (S : I → Finset ι) (d : I → ℕ) : Based ι where
  axis := Readings S d
  finite := fun i => by unfold Readings; infer_instance
  entries x := if Agree S d x then 1 else 0
  dyadic := by
    refine ⟨0, fun x => ?_⟩
    change Height 0 (if Agree S d x then 1 else 0)
    split
    · exact Height.one _
    · exact Height.zero _

def target (S : I → Finset ι) (t : I → ℕ) : Based ι :=
  labels S (fun i => 2 ^ t i)

private theorem dimension {d t n : ℕ} (hd : 0 < d) (fit : (n : ℝ) * t ≤ bits d) :
    Nonempty ((Fin n → Fin (2 ^ t)) ↪ Fin d) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow, ← mul_assoc]
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp fit

#print axioms bits_nonneg
#print axioms labels
#print axioms dimension


/-- Pack n copies of every smaller alphabet by the same embedding at
all sites that read it. Injectivity reflects mismatches as well as matches. -/
theorem select_labels (S : I → Finset ι) (d t : I → ℕ) (n : ℕ)
    (hd : ∀ i, 0 < d i) (fit : ∀ i, (n : ℝ) * t i ≤ bits (d i)) :
    ∃ e : (i : ι) → Axis (target S t).axis n i → (labels S d).axis i,
      ∀ x, (labels S d).entries (fun i => e i (x i)) = power (target S t).entries n x := by
  classical
  let b := fun i => 2 ^ t i
  let pack : (i : I) → ((Fin n → Fin (b i)) ↪ Fin (d i)) :=
    fun i => Classical.choice (dimension (hd i) (fit i))
  let e : (i : ι) → Axis (Readings S b) n i → Readings S d i :=
    fun _ x p hp => pack p (fun k => x k p hp)
  refine ⟨e,fun x => ?_⟩
  let y : Fin n → Key (Readings S b) := fun k i => x i k
  have eq : Agree S d (fun i => e i (x i)) ↔ ∀ k, Agree S b (y k) := by
    constructor
    · intro h k p i j hi hj
      exact congrFun ((pack p).injective (h p i j hi hj)) k
    · intro h p i j hi hj
      exact congrArg (pack p) (funext fun k => h k p i j hi hj)
  change (if Agree S d (fun i => e i (x i)) then (1:ℚ) else 0) =
    ∏ k, if Agree S b (y k) then 1 else 0
  by_cases all : ∀ k, Agree S b (y k)
  · rw [if_pos (eq.mpr all)]
    exact (prod_eq_one fun i _ => if_pos (all i)).symm
  · rw [if_neg (mt eq.mp all)]
    obtain ⟨k,bad⟩ := not_forall.mp all
    exact (prod_eq_zero (mem_univ k) (if_neg bad)).symm

#print axioms select_labels
end ATG.Precision
