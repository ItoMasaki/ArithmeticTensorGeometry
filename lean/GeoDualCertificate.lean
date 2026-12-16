import GeoDualQuote
import GeoDualOptimize

/-! Exponential certificates for both diagonal loads. Minimizing the
corrected mass minimizes the certified price. The original selector is
the same on both sides, so it drops out of the certificate. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real

variable {A I : Type} [Fintype A] [Fintype I]

/-- Demand loss less the discount on one particular supply branch. -/
def diagonalShift (g : ℝ) (D : Finset (Fin 4)) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) (i : I) : ℝ :=
  g * (diagonalLoad D T t - (x i : ℝ) * ((diagonalCount D (S i) : ℝ) / 2))

def splitMass (W : I → ℝ) (δ g : ℝ) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) : ℝ → ℝ :=
  interpolatedMass δ (fun i => (x i : ℝ) * W i)
    (diagonalShift g {0,2} T t S x) (diagonalShift g {1,3} T t S x)

def originalMass (W : I → ℝ) (δ : ℝ) (x : I → ℕ) : ℝ :=
  dualMass δ (fun i => (x i : ℝ) * W i) (fun _ => 0)

variable {W : I → ℝ} {δ g : ℝ} {T : A → Finset (Fin 4)} {S : I → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ} {z y : ℝ}

theorem splitMass_eq (W : I → ℝ) (δ g : ℝ) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) (z : ℝ) :
    splitMass W δ g T t S x z =
      dualMass δ (fun i => (x i : ℝ) * (W i - g * splitCharge z (S i)))
        (fun _ => g * splitLoad T t z) := by
  unfold splitMass interpolatedMass dualMass
  refine sum_congr rfl fun i _ => ?_
  unfold diagonalShift splitCharge splitLoad
  congr 2
  ring

variable [Nonempty I]

theorem splitQuote_eq (h : 0 < δ) (W : I → ℝ) (g : ℝ)
    (T : A → Finset (Fin 4)) (t : A → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ)
    (k : ℕ) (z : ℝ) :
    splitQuote W δ g T t S x k z =
      δ * (log (splitMass W δ g T t S x z) / log 2) + k * δ := by
  rw [splitQuote,add_right_comm, sumPrice_add_eq h, splitMass_eq]

/-- Equivalence for the certificate. Failure to certify at a given
split leaves the original tensor comparison undecided. -/
theorem splitQuote_le_iff (h : 0 < δ) :
    splitQuote W δ g T t S x k z ≤ sumPrice W x δ + k * δ ↔
      splitMass W δ g T t S x z ≤ originalMass W δ x := by
  rw [splitQuote,add_right_comm,add_le_add_iff_right,sumPrice_add_le_iff h,
    splitMass_eq,originalMass]

theorem splitQuote_mono (h : 0 < δ)
    (le : splitMass W δ g T t S x z ≤ splitMass W δ g T t S x y) :
    splitQuote W δ g T t S x k z ≤ splitQuote W δ g T t S x k y := by
  rw [splitQuote_eq h,splitQuote_eq h]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (log_le_log (dualMass_pos _ _ _) le) (log_pos (by norm_num : (1:ℝ) < 2)).le) h.le

variable (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
include tight

/-- A supply-sensitive sufficient condition for the exact inequality.
Both diagonal loads may be strictly positive. -/
theorem four_split_exact [DecidableEq A] (hz : z ∈ Set.Icc 0 1)
    (cert : splitMass (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) T t S x z ≤
      originalMass (fun i => width P.w (S i)) (width P.w univ) x)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero|hp
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  exact (four_split_quote P tight hz rel).trans ((splitQuote_le_iff hp).mpr cert)

/-- A minimizing split attains at least the v0.8.3 additive estimate
and works for every selector cost. -/
theorem four_split_minimum (hp : 0 < width P.w univ) (T : A → Finset (Fin 4)) (t : A → ℕ)
    (S : I → Finset (Fin 4)) (x : I → ℕ) :
    let price := splitQuote (fun i => width P.w (S i)) (width P.w univ) (diagonalGap P) T t S x
    ∃ z ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ,
      (∀ y ∈ Set.Icc (0:ℝ) 1, price k z ≤ price k y) ∧
      price k z ≤ P.quoteSupply S x k +
        diagonalGap P * min (diagonalLoad {0,2} T t) (diagonalLoad {1,3} T t) := by
  obtain ⟨z,hz,best⟩ := interpolatedMass_min (width P.w univ)
    (fun i => (x i : ℝ) * width P.w (S i))
    (diagonalShift (diagonalGap P) {0,2} T t S x) (diagonalShift (diagonalGap P) {1,3} T t S x)
  refine ⟨z,hz,fun k => ?_⟩
  have smallest (y : ℝ) (hy : y ∈ Set.Icc 0 1) :=
    splitQuote_mono (T := T) (t := t) (S := S) (x := x) (k := k) (z := z) (y := y)
      (W := fun i => width P.w (S i)) (g := diagonalGap P) hp (best y hy)
  obtain ⟨y,hy,endpoint⟩ := splitQuote_endpoint (T := T) (t := t) (S := S) (x := x) (k := k)
    P tight
  exact ⟨smallest,(smallest y hy).trans endpoint⟩

#print axioms splitMass_eq
#print axioms splitQuote_eq
#print axioms splitQuote_le_iff
#print axioms splitQuote_mono
#print axioms four_split_exact
#print axioms four_split_minimum
end ATG.Geo
