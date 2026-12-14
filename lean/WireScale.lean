import SpectralRules

/-! From closed logarithmic constraints to a spectral point at a fixed
placement. Only nonzero semiring elements require log coordinates. -/

noncomputable section
namespace ATG.Wire.Scale
open Real Filter
open scoped Topology

variable {R T : Type} [CommSemiring R]

/-- The index of zero is never used in a logarithmic law.
`cap x` is an upper bound in bits, before scaling. -/
inductive Law (idx : R → T) (scale : T) (rel : R → R → Prop) (cap : R → ℝ) :
    Rule T → Prop
  | nonneg : Law idx scale rel cap (.positive scale)
  | unit : Law idx scale rel cap (.vanish (idx 1))
  | positive {x : R} (hx : x ≠ 0) : Law idx scale rel cap (.positive (idx x))
  | rank {x : R} (hx : x ≠ 0) : Law idx scale rel cap (.rank (idx x) scale (cap x))
  | mono {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : rel x y) :
      Law idx scale rel cap (.mono (idx x) (idx y))
  | product {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
      Law idx scale rel cap (.product (idx x) (idx y) (idx (x*y)))
  | direct {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
      Law idx scale rel cap (.direct (idx x) (idx y) (idx (x+y)) scale)

variable {idx : R → T} {scale : T} {rel : R → R → Prop} {cap : R → ℝ} {H : T → ℝ}

def Valid (idx : R → T) (scale : T) (rel : R → R → Prop) (cap : R → ℝ)
    (H : T → ℝ) := ∀ r, Law idx scale rel cap r → r.Holds H

theorem closed : IsClosed {h | Valid idx scale rel cap h} := by
  rw [show {h | Valid idx scale rel cap h} = ⋂ r, ⋂ (_ : Law idx scale rel cap r),
      {h | r.Holds h} by ext; simp [Valid]]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => r.closed

theorem limit {ι : Type} {l : Filter ι} [NeBot l] {f : ι → T → ℝ}
    (hf : ∀ᶠ i in l, Valid idx scale rel cap (f i))
    (conv : ∀ t, Tendsto (fun i => f i t) l (𝓝 (H t))) :
    Valid idx scale rel cap H :=
  closed.mem_of_tendsto (tendsto_pi_nhds.mpr conv) hf

/-- At scale zero the rank cap and nonnegativity force *every* nonzero
evaluation to vanish. No ratio with a zero denominator is taken. -/
theorem at_zero (valid : Valid idx scale rel cap H) (hz : H scale = 0)
    {x : R} (hx : x ≠ 0) : H (idx x) = 0 := by
  have u : H (idx x) ≤ H scale * cap x := valid _ (.rank hx)
  rw [hz, zero_mul] at u
  exact le_antisymm u (valid _ (.positive hx))

/-- Structural requirements on the finite tensor semiring and restriction.
The relation points from the restricted tensor to the source. -/
structure Algebraic (rel : R → R → Prop) : Prop where
  unit : (1 : R) ≠ 0
  sum : ∀ x y : R, x ≠ 0 → y ≠ 0 → x+y ≠ 0
  prod : ∀ x y : R, x ≠ 0 → y ≠ 0 → x*y ≠ 0
  zero : ∀ x, rel x 0 → x = 0

open scoped Classical
def value (idx : R → T) (scale : T) (H : T → ℝ) (x : R) :=
  if x = 0 then 0 else exp (log 2 * H (idx x) / H scale)

/-- A homomorphism on the entire semiring, including zero. -/
def point (alg : Algebraic rel) (v : Valid idx scale rel cap H) (pos : 0 < H scale) :
    R →+* ℝ where
  toFun := value idx scale H
  map_zero' := by simp [value]
  map_one' := by
    have h : H (idx 1) = 0 := v _ .unit
    simp [value,alg.unit,h]
  map_add' x y := by
    by_cases hx : x = 0
    · simp [hx,value]
    by_cases hy : y = 0
    · simp [hy,value]
    simp only [value, if_neg hx, if_neg hy, if_neg (alg.sum x y hx hy)]
    exact v _ (.direct hx hy) pos
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx,value]
    by_cases hy : y = 0
    · simp [hy,value]
    have h : H (idx (x*y)) = H (idx x) + H (idx y) := v _ (.product hx hy)
    simp only [value, if_neg hx, if_neg hy, if_neg (alg.prod x y hx hy),
      h, mul_add, add_div, exp_add]

variable (alg : Algebraic rel) (v : Valid idx scale rel cap H) (pos : 0 < H scale)

theorem point_nonneg (x : R) : 0 ≤ point alg v pos x := by
  change 0 ≤ value idx scale H x
  unfold value
  split <;> positivity

theorem point_mono (x y : R) (h : rel x y) :
    point alg v pos x ≤ point alg v pos y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact point_nonneg _ _ _ _
  have hy : y ≠ 0 := fun eq => hx (alg.zero x (eq ▸ h))
  change value idx scale H x ≤ value idx scale H y
  simp only [value, if_neg hx, if_neg hy]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (v _ (.mono hx hy h)) (log_pos (by norm_num)).le) pos.le)

theorem recover (x : R) (hx : x ≠ 0) :
    0 < point alg v pos x ∧ H (idx x) = H scale * (log (point alg v pos x) / log 2) := by
  change 0 < value idx scale H x ∧ H (idx x) = H scale * (log (value idx scale H x) / log 2)
  simp only [value, if_neg hx, log_exp]
  refine ⟨exp_pos _, ?_⟩
  have hp : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

include alg v in
theorem classify :
    (H scale = 0 ∧ ∀ x : R, x ≠ 0 → H (idx x) = 0) ∨
    (0 < H scale ∧ ∃ φ : R →+* ℝ, (∀ x, 0 ≤ φ x) ∧
      (∀ x y, rel x y → φ x ≤ φ y) ∧
      ∀ x : R, x ≠ 0 → 0 < φ x ∧ H (idx x) = H scale * (log (φ x) / log 2)) := by
  rcases (show 0 ≤ H scale from v _ .nonneg).eq_or_lt with hz|hp
  · exact .inl ⟨hz.symm,fun _ hx => at_zero v hz.symm hx⟩
  · exact .inr ⟨hp,point alg v hp,point_nonneg alg v hp,point_mono alg v hp,recover alg v hp⟩

include alg in
/-- At scale zero no spectral point is needed. -/
theorem of_zero (hz : H scale = 0) (h : ∀ x : R, x ≠ 0 → H (idx x) = 0) :
    Valid idx scale rel cap H := by
  intro r law
  cases law with
  | nonneg => exact le_of_eq hz.symm
  | unit => exact h _ alg.unit
  | positive hx => exact le_of_eq (h _ hx).symm
  | rank hx => simp [Rule.Holds,h _ hx,hz]
  | mono hx hy _ => simp [Rule.Holds,h _ hx,h _ hy]
  | product hx hy =>
    simp [Rule.Holds,h _ hx,h _ hy,h _ (alg.prod _ _ hx hy)]
  | direct _ _ => simp [Rule.Holds,hz]

include alg in
/-- Conversely, a monotone semiring homomorphism yields all the closed
rules. The rank comparison is in the semiring itself. Normalization on
natural-number diagonal tensors follows from the homomorphism laws. -/
theorem of_point (φ : R →+* ℝ) (mono : ∀ x y, rel x y → φ x ≤ φ y)
    (rank : R → ℕ) (bounds : ∀ x, x ≠ 0 → rel 1 x ∧ rel x (rank x : R))
    (nonneg : 0 ≤ H scale)
    (eq : ∀ x, x ≠ 0 → H (idx x) = H scale * (log (φ x) / log 2)) :
    Valid idx scale rel (fun x => log (rank x) / log 2) H := by
  have lower (x : R) (hx : x ≠ 0) : 1 ≤ φ x := by
    simpa only [map_one] using mono _ _ (bounds x hx).1
  have positive (x : R) (hx : x ≠ 0) : 0 < φ x := zero_lt_one.trans_le (lower x hx)
  have hp : 0 < log 2 := log_pos (by norm_num)
  intro r law
  cases law with
  | nonneg => exact nonneg
  | unit => simp [Rule.Holds,eq _ alg.unit]
  | positive hx =>
    rw [Rule.Holds, eq _ hx]
    exact mul_nonneg nonneg (div_nonneg (log_nonneg (lower _ hx)) hp.le)
  | @rank x hx =>
    have upper : φ x ≤ (rank x : ℝ) := by
      simpa only [map_natCast] using mono _ _ (bounds x hx).2
    rw [Rule.Holds, eq _ hx]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (log_le_log (positive x hx) upper) hp.le) nonneg
  | mono hx hy h =>
    rw [Rule.Holds, eq _ hx, eq _ hy]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (log_le_log (positive _ hx) (mono _ _ h)) hp.le) nonneg
  | product hx hy =>
    rw [Rule.Holds, eq _ (alg.prod _ _ hx hy), eq _ hx, eq _ hy, map_mul,
      log_mul (positive _ hx).ne' (positive _ hy).ne', add_div, mul_add]
  | direct hx hy =>
    intro hs
    have eval (x : R) (hx : x ≠ 0) : exp (log 2 * H (idx x) / H scale) = φ x := by
      rw [eq _ hx, show log 2 * (H scale * (log (φ x) / log 2)) / H scale =
        log (φ x) by field_simp, exp_log (positive _ hx)]
    rw [eval _ (alg.sum _ _ hx hy),eval _ hx,eval _ hy,map_add]

#print axioms of_zero
#print axioms of_point
#print axioms closed
#print axioms limit
#print axioms classify
end ATG.Wire.Scale
