import ModularSegment

/-! Eliminate a formal pair of wire bundles at the price level. The
integer bundle on the old segment loses at most one bit. No modular
comparison is inferred here from numerical bounds. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset
open scoped Classical
variable {ι : Type} {n : ℕ}

/-- Retain old factors. A new wire contributes a unit to this product. -/
def oldFactor : Mark ι → Based ι
  | .inl X => X.val
  | .inr _ => diag ∅ 1

def share (ρ : ℝ) : Mark ι → ℝ
  | .inl _ => 0
  | .inr true => ρ
  | .inr false => 1-ρ

def load (ρ : ℝ) (v : Fin n ↪ Mark ι) (d : Fin n → ℕ) : ℝ :=
  ∑ i, share ρ (v i) * (d i : ℝ)

theorem load_pair (ρ : ℝ) {v : Fin n ↪ Mark ι}
    {i j : Fin n} (hi : v i = .inr true) (hj : v j = .inr false) (d : Fin n → ℕ) :
    load ρ v d = ρ * d i + (1-ρ) * d j := by
  have one (k : Fin n) : share ρ (v k) * d k =
      (if k = i then ρ * d k else 0) + (if k = j then (1-ρ) * d k else 0) := by
    have ti : k = i ↔ v k = .inr true := by rw [← hi,v.injective.eq_iff]
    have tj : k = j ↔ v k = .inr false := by rw [← hj,v.injective.eq_iff]
    simp only [ti,tj]
    rcases v k with u|(_|_) <;> simp [share]
  simp only [load,one,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem load_balanced (ρ : ℝ) {v : Fin n ↪ Mark ι}
    (h : (↑(wires ι) : Set _) ⊆ Set.range v) (e : ℕ) :
    load ρ v (fun _ => e) = e := by
  obtain ⟨i,hi⟩ := h (show Sum.inr true ∈ wires ι by simp [wires])
  obtain ⟨j,hj⟩ := h (show Sum.inr false ∈ wires ι by simp [wires])
  rw [load_pair ρ hi hj]
  ring

/-- Summing the rounded wire budgets over any word always pays
for transmitting its smaller total bundle. -/
theorem routing_budget {J : Type} [Fintype J] {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (u v : J → ℕ) :
    min (∑ j, u j) (∑ j, v j) ≤ ∑ j, ⌈ρ * u j + (1-ρ) * v j⌉₊ := by
  have bound : ρ * (∑ j, (u j : ℝ)) + (1-ρ) * (∑ j, (v j : ℝ)) ≤
      ∑ j, (↑⌈ρ * u j + (1-ρ) * v j⌉₊ : ℝ) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => Nat.le_ceil _
  have aux (x y : ℝ) : min x y ≤ ρ*x + (1-ρ)*y := by
    rcases le_total x y with le|le
    · rw [min_eq_left le]
      nlinarith
    · rw [min_eq_right le]
      nlinarith
  exact_mod_cast (aux _ _).trans bound

variable [Fintype ι] [DecidableEq ι] (P : ModularPoint ι)
    (a b : ι) {ρ : ℝ} (v : Fin n ↪ Mark ι) (d : Fin n → ℕ)

def roundedBundle (a b : ι) (ρ : ℝ) (v : Fin n ↪ Mark ι) (d : Fin n → ℕ) :=
  pointProd fun k : Bool => if k then Comparison.bundle (oldFactor ∘ v) d
    else diag {a,b} ⌈load ρ v d⌉₊

theorem request_mul (ρ : ℝ) (m : Mark ι) :
    P.request a b ρ m = P.Φ (oldFactor m) * P.Φ (diag {a,b} 1) ^ share ρ m := by
  have unit : P.Φ (diag ∅ 1) = 1 := P.diag_small (by simp)
  have pow (t : ℝ) : P.Φ (diag {a,b} 1)^t = (2:ℝ)^(t * P.wire a b) := by
    rw [P.diag_eq,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm]
    rfl
  rcases m with x|(_|_) <;> simp only [request,oldFactor,share,unit,pow,one_mul,
    zero_mul,Real.rpow_zero,mul_one]

theorem request_bundle (ρ : ℝ) :
    (∏ i, P.request a b ρ (v i) ^ d i) =
      P.Φ (Comparison.bundle (oldFactor ∘ v) d) * P.Φ (diag {a,b} 1) ^ load ρ v d := by
  have pos := zero_lt_one.trans_le (P.one_le_diag {a,b})
  rw [Comparison.eval_bundle,load,Real.rpow_sum_of_pos pos,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [P.request_mul a b ρ,mul_pow,Real.rpow_mul_natCast pos.le]
  rfl

theorem eval_rounded (ρ : ℝ) :
    P.Φ (roundedBundle a b ρ v d) =
      P.Φ (Comparison.bundle (oldFactor ∘ v) d) * P.Φ (diag {a,b} 1) ^ ⌈load ρ v d⌉₊ := by
  rw [roundedBundle,P.product,Fintype.prod_bool]
  simp only [Bool.false_eq_true,if_false,if_true]
  rw [P.on_diag]

theorem eval_balanced (ρ : ℝ) (h : (↑(wires ι) : Set _) ⊆ Set.range v) (e : ℕ) :
    P.Φ (roundedBundle a b ρ v (fun _ => e)) = amplifyBase (P.request a b ρ ∘ v) e := by
  unfold amplifyBase
  simp only [Function.comp_apply]
  rw [P.eval_rounded,P.request_bundle,load_balanced ρ h,Nat.ceil_natCast,Real.rpow_natCast]

variable [Nonempty ι]

theorem eval_rounded_le (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    P.Φ (roundedBundle a b ρ v d) ≤ 2 * ∏ i, P.request a b ρ (v i) ^ d i := by
  have hload : 0 ≤ load ρ v d := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg _ (Nat.cast_nonneg _)
    rcases v i with x|(_|_) <;> simp [share,lo,hi]
  have pos := zero_lt_one.trans_le (P.one_le_diag {a,b})
  rw [P.eval_rounded,P.request_bundle,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
  rw [← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le (P.one_le_diag _) (Nat.ceil_lt_add_one hload).le).trans
  rw [Real.rpow_add pos,Real.rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right ((P.diag_mono (subset_univ _)).trans_eq P.diag_univ)
    (Real.rpow_nonneg pos.le _)

#print axioms load_balanced
#print axioms routing_budget
#print axioms eval_balanced
#print axioms eval_rounded_le
end ATG.Precision.ModularPoint
