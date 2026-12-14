import WireOptimum

/-! Two terminals at distance one. The nonzero diagonal tensors have
natural ranks. Index zero is unused and fixed at zero. -/
noncomputable section
namespace ATG.Wire.Diagonal
open Real

private def coord (x : Bool) : ℝ := if x then 1 else 0

local instance unitMetric : MetricSpace Bool := MetricSpace.induced coord
  (by intro x y; cases x <;> cases y <;> simp [coord]) inferInstance

def chart : Chart ℕ where
  R := ℕ
  idx := id
  scale := 2
  rel := (· ≤ ·)
  algebraic := ⟨one_ne_zero, fun _ _ _ _ => by omega,
    fun _ _ => Nat.mul_ne_zero, fun _ h => Nat.eq_zero_of_le_zero h⟩
  rank := id
  bounds := fun x hx => ⟨Nat.one_le_iff_ne_zero.mpr hx, by simp⟩

def bits (n : ℕ) := log n / log 2

theorem bits_nonneg (n : ℕ) : 0 ≤ bits n := by
  by_cases hn : n = 0
  · simp [bits, hn]
  exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
    (log_pos (by norm_num)).le

theorem bits_two : bits 2 = 1 := by
  have h : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  simp [bits,h]

def sys : System Bool ℕ where
  sites := fun n => if n = 1 then ∅ else {false,true}
  wire := fun x y => if x = y then 1 else 2
  ends := by intro x y z; cases x <;> cases y <;> cases z <;> simp
  load := fun n _ => bits n
  nonneg := fun n _ => bits_nonneg n
  rules := {r | chart.Law r ∨ r = .vanish 0}

/-- Also expose individual chart rules for subsets supporting just the unit. -/
def atlas : Atlas sys where
  charts := {chart}
  extra := sys.rules
  laws := by rintro C (rfl : C = chart) r hr; exact Or.inl hr
  compatibility := Set.Subset.rfl
  cover := fun _ _ hr _ => Or.inl hr

theorem spectral : chart.Spectral bits := by
  right
  refine ⟨show 0 < bits 2 by rw [bits_two]; norm_num, Nat.castRingHom ℝ, ?_, ?_, ?_⟩
  · intro n
    exact Nat.cast_nonneg (α := ℝ) (n : ℕ)
  · change ∀ m n : ℕ, m ≤ n → (m : ℝ) ≤ n
    exact fun _ _ h => Nat.cast_le.mpr h
  · change ∀ n : ℕ, n ≠ 0 → 0 < (n : ℝ) ∧ bits n = bits 2 * bits n
    intro n hn
    exact ⟨by exact_mod_cast Nat.pos_of_ne_zero hn, by rw [bits_two,one_mul]⟩

theorem flat : atlas.Flat bits := by
  refine ⟨?_, ?_, ?_⟩
  · rintro C (rfl : C = chart)
    exact spectral
  · intro r hr
    rcases (show chart.Law r ∨ r = .vanish 0 from hr) with h | rfl
    · exact (chart.spectral_iff bits).mp spectral r h
    · simp [Rule.Holds,bits]
  · intro x y
    change bits (if x = y then 1 else 2) = dist (coord x) (coord y)
    have b1 : bits 1 = 0 := by simp [bits]
    cases x <;> cases y <;> norm_num [coord, Real.dist_eq,bits_two,b1]

theorem unique {h : ℕ → ℝ} (ok : atlas.Flat h) : h = bits := by
  have scale : h 2 = 1 :=
    (show h 2 = dist false true from ok.2.2 false true).trans
      ((show bits 2 = dist false true from flat.2.2 false true).symm.trans bits_two)
  funext n
  by_cases hn : n = 0
  · subst n
    have hz : h 0 = 0 := ok.2.1 (.vanish 0) (Or.inr rfl)
    simp [hz,bits]
  rcases ok.1 chart (Set.mem_singleton _) with ⟨hz,_⟩ | ⟨_,φ,_,_,eq⟩
  · exact absurd (scale.symm.trans hz) one_ne_zero
  · change ℕ →+* ℝ at φ
    have hn' : h n = h 2 * (log (φ n) / log 2) := (eq n hn).2
    have cast : φ n = (n : ℝ) := map_natCast φ n
    rw [scale, one_mul, cast] at hn'
    exact hn'

theorem gathering : atlas.Gathering := by
  constructor
  · intro h ok
    rw [unique ok]
    exact bits_nonneg
  · intro h ok o t
    rw [unique ok]
    have b1 : bits 1 = 0 := by simp [bits]
    by_cases ht : t = 1
    · simp [ht,sys,b1]
    cases o <;> simp [sys,ht,bits_two,b1]

theorem optimum_four : atlas.optimum 4 = 2 := by
  obtain ⟨h,ok,eq,_⟩ := atlas.attained false gathering ⟨bits,flat⟩ 4
  have prod : bits 4 = bits 2 + bits 2 :=
    (chart.spectral_iff bits).mp spectral _
      (.product (x := (2 : ℕ)) (y := (2 : ℕ)) (by decide) (by decide))
  rw [← eq, unique ok,prod,bits_two]
  norm_num

theorem tests_four (seed : Finset Bool) (b : ℝ) : atlas.Tested false seed 4 b ↔ 2 ≤ b := by
  rw [← atlas.optimum_iff_tests false seed gathering ⟨bits,flat⟩, optimum_four]

#print axioms flat
#print axioms gathering
#print axioms optimum_four
#print axioms tests_four
end ATG.Wire.Diagonal
