import LiftRadixDyadic

/-! Shared control of a digit expansion. The schedule contains no tensor
entries or output indices. The evaluator reads entries only as factors. -/
noncomputable section
namespace ATG.Shared
open Finset ATG.Radix
variable {I P : Type} [DecidableEq I] [Fintype P]

structure Schedule (P : Type) where
  D : ℕ
  M : ℕ
  h : ℕ
  r : ℕ
  cut : ℕ
  e : P → ℤ

abbrev Values (I P : Type) := Finset I → Finset I → P → ℤ

namespace Schedule
variable (S : Schedule P) (v : Values I P) (N : I → ℝ)

def walk : ℕ → Finset I → ℤ → ℝ
  | 0, s, d => (S.D : ℝ)^d * ∏ i ∈ s, N i
  | g+1, s, d =>
    if s.card ≤ S.cut then (S.D : ℝ)^d * ∏ i ∈ s, N i
    else if d < ((S.M+S.h*(S.r-1) : ℕ) : ℤ) then 0
    else ∑ t ∈ s.powerset, if t.card < S.r then 0 else
      ∑ q ∈ (s \ t).powerset, ∑ p, (v t q p : ℝ) *
        walk g ((s \ t) \ q) (d+S.e p)

def start (g : ℕ) (s : Finset I) (d : ℤ) : ℝ :=
  ∑ t ∈ s.powerset, ∑ p, (v ∅ t p : ℝ) * S.walk v N g (s \ t) (d+S.e p)

def Near (x y ε : ℝ) : Prop :=
  ∃ z : ℤ, |x - ((S.D : ℝ)^S.M * z + y)| ≤ ε

variable {S} {x y ε δ : ℝ}

omit [Fintype P] [DecidableEq I]

theorem same (h : x = y) (nn : 0 ≤ ε) : S.Near x y ε := ⟨0,by simpa [h]⟩

theorem Near.round (a : S.Near y x ε) {z : ℝ} (e : |z-y| ≤ δ) :
    S.Near z x (δ+ε) := by
  obtain ⟨k,h⟩ := a
  exact ⟨k,(abs_sub_le _ y _).trans (add_le_add e h)⟩

theorem sumNear {J : Type} (s : Finset J) (f g : J → ℝ)
    (ok : ∀ j ∈ s, S.Near (f j) (g j) ε) :
    S.Near (∑ j ∈ s, f j) (∑ j ∈ s, g j) (s.card * ε) := by
  classical
  unfold Near at ok
  choose! k hk using ok
  refine ⟨∑ j ∈ s, k j,?_⟩
  rw [Int.cast_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum hk).trans (by simp))

theorem subsets {b : ℕ} (s : Finset I) (f g : Finset I → ℝ)
    (hs : s.card ≤ b) (he : 0 ≤ ε) (ok : ∀ t ⊆ s, S.Near (f t) (g t) ε) :
    S.Near (∑ t ∈ s.powerset, f t) (∑ t ∈ s.powerset, g t) (2^b * ε) := by
  obtain ⟨k,h⟩ := sumNear s.powerset f g (fun t ht => ok t (mem_powerset.mp ht))
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat] at h
  exact ⟨k,h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) he)⟩

end Schedule

structure Matches {B : Budget I} (R : Rules B P) (S : Schedule P) (v : Values I P) : Prop where
  base : S.D = B.D
  modulus : S.M = B.M
  grid : S.h = R.h
  step : S.r = R.r
  cut : S.cut = B.cut
  shift : ∀ t q, (R.groups t q).e = S.e
  digits : ∀ t q, (R.groups t q).v = v t q

#print axioms Schedule.sumNear
end ATG.Shared
