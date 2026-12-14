import WireProduct

/-! Derive the gathering bound from restrictions of nonzero tensors.
A star has one wire of the local dimension from each occupied site
to the origin. No inequality on spectral evaluations is assumed. -/
noncomputable section
namespace ATG.Wire
open Finset Real
variable {E T : Type}

namespace Chart
variable {C : Chart T}

/-- Natural labels on one fixed support. Restriction permits dropping
letters and tensor product multiplies the alphabet sizes. -/
structure Labels (C : Chart T) where
  label : ℕ →* C.R
  drop : ∀ {m n : ℕ}, 0 < m → m ≤ n → C.rel (label m) (label n)

namespace Labels
variable (L : C.Labels)

theorem nz {n : ℕ} (hn : 0 < n) : L.label n ≠ 0 := by
  intro e
  have r := L.drop (show 0 < 1 by decide) hn
  rw [map_one, e] at r
  exact C.algebraic.unit (C.algebraic.zero _ r)

variable {h : T → ℝ}

theorem power (spec : C.Spectral h) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    h (C.idx (L.label (n ^ k))) = k * h (C.idx (L.label n)) := by
  have law := (C.spectral_iff h).mp spec
  induction k with
  | zero =>
    rw [pow_zero, map_one, Nat.cast_zero, zero_mul]
    exact law _ .unit
  | succ k ih =>
    have mul : h (C.idx (L.label (n ^ k) * L.label n)) =
        h (C.idx (L.label (n ^ k))) + h (C.idx (L.label n)) :=
      law _ (.product (L.nz (pow_pos hn k)) (L.nz hn))
    rw [pow_succ, map_mul, mul, ih, Nat.cast_succ, add_mul, one_mul]

theorem compare (spec : C.Spectral h) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {k m : ℕ} (le : k * log (a : ℝ) ≤ m * log (b : ℝ)) :
    k * h (C.idx (L.label a)) ≤ m * h (C.idx (L.label b)) := by
  have sizes : a ^ k ≤ b ^ m := by
    rw [← log_pow, ← log_pow] at le
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_pow]
    exact (log_le_log_iff (by positivity) (by positivity)).mp le
  rw [← L.power spec ha k, ← L.power spec hb m]
  exact (C.spectral_iff h).mp spec _ (.mono (L.nz (pow_pos ha k))
    (L.nz (pow_pos hb m)) (L.drop (pow_pos ha k) sizes))

private theorem cancel_constant {x y c : ℝ}
    (bounds : ∀ k : ℕ, k * x ≤ k * y + c) : x ≤ y := by
  by_contra! hxy
  obtain ⟨k,hk⟩ := exists_nat_gt (c / (x - y))
  have lt := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hk
  linarith only [lt,bounds k]

/-- The binary wire determines every label price, including at zero scale.
The rounding error from comparing powers is at most one bit in either direction. -/
theorem price (spec : C.Spectral h) {n : ℕ} (hn : 0 < n) :
    h (C.idx (L.label n)) = log (n : ℝ) / log 2 * h (C.idx (L.label 2)) := by
  have two : 0 < 2 := by decide
  have bit : 0 ≤ h (C.idx (L.label 2)) := (C.spectral_iff h).mp spec _ (.positive (L.nz two))
  have logpos : 0 < log 2 := log_pos (by norm_num)
  have both (k : ℕ) :
      k * h (C.idx (L.label n)) ≤
        k * (log (n : ℝ) / log 2 * h (C.idx (L.label 2))) + h (C.idx (L.label 2)) ∧
      k * (log (n : ℝ) / log 2 * h (C.idx (L.label 2))) ≤
        k * h (C.idx (L.label n)) + h (C.idx (L.label 2)) := by
    let x := (k : ℝ) * (log (n : ℝ) / log 2)
    let m := ⌊x⌋₊
    have lo : (m : ℝ) ≤ x :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg k)
        (div_nonneg (log_natCast_nonneg _) logpos.le))
    have hi : x ≤ (↑(m + 1) : ℝ) := by simpa [m] using (Nat.lt_floor_add_one x).le
    have a := L.compare spec hn two (k := k) (m := m+1) (by
      rw [Nat.cast_ofNat]
      exact (div_le_iff₀ logpos).mp (by rw [mul_div_assoc]; exact hi))
    have b := L.compare spec two hn (k := m) (m := k) (by
      rw [Nat.cast_ofNat]
      exact (le_div_iff₀ logpos).mp (by rw [mul_div_assoc]; exact lo))
    rw [Nat.cast_succ] at hi a
    have eq : k * (log (n : ℝ) / log 2 * h (C.idx (L.label 2))) =
        x * h (C.idx (L.label 2)) := (mul_assoc _ _ _).symm
    rw [eq]
    constructor
    · linarith only [a, mul_le_mul_of_nonneg_right lo bit]
    · linarith only [b, mul_le_mul_of_nonneg_right hi bit]
  exact le_antisymm (cancel_constant fun k => (both k).1) (cancel_constant fun k => (both k).2)

#print axioms price
end Labels


/-- A realization of the star restriction in a single chart. The tensor
at the center that emits the legs is local and has value zero. The star
itself is just a product of labels with no rounding of their dimensions. -/
structure Star (C : Chart T) (S : System E T) (t : T) (o : E) where
  tensor : C.R
  nonzero : tensor ≠ 0
  name : C.idx tensor = t
  edge : ↥(S.sites t) → C.Labels
  binary : ∀ x, C.idx ((edge x).label 2) = S.wire x o
  dim : ↥(S.sites t) → ℕ
  positive : ∀ x, 0 < dim x
  load : ∀ x : ↥(S.sites t), S.load t x = log (dim x : ℝ) / log 2
  restrict : C.rel tensor (∏ x, (edge x).label (dim x))

theorem Star.estimate {S : System E T} {t : T} {o : E} (s : C.Star S t o)
    {h : T → ℝ} (spec : C.Spectral h) :
    0 ≤ h t ∧ h t ≤ ∑ x ∈ S.sites t, S.load t x * h (S.wire x o) := by
  have laws := (C.spectral_iff h).mp spec
  obtain ⟨nz,prod⟩ := C.product_value spec (fun x => (s.edge x).label (s.dim x))
    (fun x => (s.edge x).nz (s.positive x)) univ
  constructor
  · rw [← s.name]
    exact laws _ (.positive s.nonzero)
  · rw [← sum_attach (S.sites t) (fun x => S.load t x * h (S.wire x o))]
    calc
      _ = h (C.idx s.tensor) := congrArg h s.name.symm
      _ ≤ _ := show h (C.idx s.tensor) ≤ h (C.idx (∏ x, (s.edge x).label (s.dim x))) from
        laws _ (.mono s.nonzero nz s.restrict)
      _ = _ := prod
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [(s.edge x).price spec (s.positive x), s.binary, s.load]
#print axioms Star.estimate
end Chart

namespace Atlas
variable [DecidableEq T] {S : System E T} (A : Atlas S)

def StarCovered : Prop :=
  ∀ t o, ∃ C ∈ A.charts, Nonempty (C.Star S t o)

def LocalStars (U : Finset E) : Prop :=
  ∀ t, S.sites t ⊆ U → ∀ o ∈ U,
    ∃ C ∈ A.charts, C.Supported S U ∧ Nonempty (C.Star S t o)

theorem cover_of_local [DecidableEq E] (all : ∀ U, A.LocalStars U) : A.StarCovered := by
  intro t o
  obtain ⟨C,mem,_,star⟩ := all (insert o (S.sites t)) t (subset_insert _ _) o (mem_insert_self _ _)
  exact ⟨C,mem,star⟩

variable [PseudoMetricSpace E]

theorem gathering_of_stars (o : E) (cover : A.StarCovered) : A.Gathering := by
  constructor
  · intro h ok t
    obtain ⟨C,mem,⟨s⟩⟩ := cover t o
    exact (s.estimate (ok.1 C mem)).1
  · intro h ok p t
    obtain ⟨C,mem,⟨s⟩⟩ := cover t p
    exact (s.estimate (ok.1 C mem)).2

universe u

theorem pullback_of_stars {U : Finset E} (origin : ↥U) (cover : A.LocalStars U)
    {Y : Type u} [PseudoMetricSpace Y] {f : ↥U → Y} {h : T → ℝ}
    (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (wire : ∀ x y : ↥U, h (S.wire x y) = dist (f x) (f y))
    (spectral : A.Local U h) :
    A.Pullback U f h := by
  refine ⟨short,wire,spectral,?_,?_⟩
  · intro t ht
    obtain ⟨C,mem,supp,⟨s⟩⟩ := cover t ht origin origin.property
    exact (s.estimate (spectral.1 C mem supp)).1
  · intro o ho t ht
    obtain ⟨C,mem,supp,⟨s⟩⟩ := cover t ht o ho
    exact (s.estimate (spectral.1 C mem supp)).2

#print axioms gathering_of_stars
#print axioms pullback_of_stars
end Atlas
end ATG.Wire
