import LiftRadixRec

/-! Construct all group expansions using one rounding per local entry.
The index T can contain the group, party, copy, input and output coordinates. -/
noncomputable section
namespace ATG.Radix
open Finset

variable {I ι T J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {D H m W : ℕ}

def loss (D H W n m : ℕ) : ℝ :=
  W * (n * ((D : ℝ)^H)^n * ((D : ℝ)^m)⁻¹)

theorem buildGroups (hd : 2 ≤ D) (m : ℕ) (x : T → ℝ)
    (hx : ∀ t, |x t| ≤ (D : ℝ)^H) (W : ℕ) :
    ∃ a : T → Fin m → ℤ, (∀ t i, |a t i| ≤ D) ∧
    ∀ (w : J → ℤ) (idx : J → ι → T), (∑ j, |w j|) ≤ W →
      ∃ G : Group D (ι → Fin m) (contract w idx x) (Fintype.card ι*m)
        (Fintype.card ι*H) (1 + W*(D : ℝ)^Fintype.card ι)
        (loss D H W (Fintype.card ι) m),
        G.e = exponent H ∧ G.v = plane w idx a := by
  obtain ⟨a,ha,he⟩ := rounded (ι := ι) (J := J) hd m x hx
  refine ⟨a,ha,fun w idx hw => ?_⟩
  refine ⟨⟨exponent H,plane w idx a,?_,?_,?_⟩,rfl,rfl⟩
  · intro p
    simpa using exponent_bounds H p
  · intro p
    have h := (plane_bound w idx a ha p).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))
    apply le_add_of_nonneg_of_le zero_le_one
    exact_mod_cast h
  · have h : ∑ j, |(w j : ℝ)| ≤ W := by exact_mod_cast hw
    exact (he w idx).trans (mul_le_mul_of_nonneg_right h (by positivity))

def limits (D M cut g low high : ℕ) (U : ℝ) (d u : ℤ) (N : I → ℝ) : Budget I :=
  ⟨D,M,cut,d - (g+1 : ℕ)* (low : ℤ),d + (g+1 : ℕ)* (high : ℤ),
    |(u : ℝ)| * U^(g+1),N⟩

def rate (b w : ℕ) (τ : ℝ) : ℕ → ℝ
  | 0 => τ
  | g+1 => 2^b * (2^b * (τ + w * rate b w τ g))

def total (b w g : ℕ) (τ : ℝ) := 2^b * (τ + w * rate b w τ g)

theorem rate_eq {B : Budget I} {P : Type} [Fintype P] (R : Rules B P) (b g : ℕ) :
    R.cost b g = rate b (Fintype.card P) R.τ g := by
  induction g with
  | zero => rfl
  | succ g ih => rw [Rules.cost,rate,ih]

theorem run {P : Type} [Fintype P] (hd : 2 ≤ D) (A N : I → ℝ) (Z : I → ℤ)
    (b g r h M cut low high : ℕ) (d u : ℤ) (s : Finset I)
    (ν U ε : ℝ) (hν : 0 ≤ ν) (unit : ν ≤ 1) (one : 1 ≤ U) (he : 0 ≤ ε)
    (split : ∀ i, (Z i : ℝ) = A i + N i)
    (grid : ∀ i, ∃ v : ℤ, (D : ℝ)^h * A i = v)
    (small : ∀ i, |N i| ≤ ν) (size : s.card ≤ b) (fuel : b ≤ g*r)
    (groups : ∀ t q : Finset I,
      Nonempty (Group D P ((∏ i ∈ t, -A i) * ∏ i ∈ q, A i) low high U ε)) :
    let B := limits D M cut g low high U d u N
    B.Cert ((D : ℝ)^d * u * ∏ i ∈ s, (Z i : ℝ))
      (total b (Fintype.card P) g (max ((D : ℝ)^(M+h*(r-1))*B.cap*ν^(cut+1))
        ((D : ℝ)^B.hi*B.cap*ε))) := by
  let B := limits D M cut g low high U d u N
  let τ := max ((D : ℝ)^(M+h*(r-1))*B.cap*ν^(cut+1)) ((D : ℝ)^B.hi*B.cap*ε)
  have hu := zero_le_one.trans one
  let R : Rules B P := ⟨A,Z,h,r,low,high,U,ν,ε,τ,hd,split,grid,small,hν,unit,one,
    by change 0 ≤ |(u : ℝ)| * U^(g+1); positivity,he,le_max_left _ _,le_max_right _ _,
    fun t q => Classical.choice (groups t q)⟩
  have room : R.Room (g+1) d u := by
    refine ⟨?_,le_rfl,le_rfl⟩
    change d - ((g+1 : ℕ) : ℤ)*low + ((g+1 : ℕ) : ℤ)*low ≤ d
    omega
  have result := R.initial b g s d u size fuel room
  rw [rate_eq] at result
  exact result

#print axioms buildGroups
#print axioms run
end ATG.Radix
