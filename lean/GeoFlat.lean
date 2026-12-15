import GeoPrice

/-! The full Precision.Flat interface for a cut pseudometric. A support
has width δ when both sides read it and width zero otherwise. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] {δ : ℝ}

def spanPrice (L : Finset ι) (δ : ℝ) (s : Finset ι) : ℝ :=
  if Cross L s then δ else 0

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem sum_formula (L : Finset ι) (S : I → Finset ι) (x : I → ℕ) (hp : 0 < δ) :
    sumPrice (fun i => spanPrice L δ (S i)) x δ = δ * bits (branches L S x) := by
  rw [sumPrice,if_neg hp.ne',bits,branches,Nat.cast_sum]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  unfold spanPrice
  by_cases h : Cross L (S i)
  · simp only [if_pos h,mul_div_cancel_right₀ _ hp.ne',Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
  · simp [h]

variable [DecidableEq I]

def cutFlat (S : I → Finset ι) (L : Finset ι) (hc : Cross L univ) (hp : 0 < δ) :
    Flat S (fun i => spanPrice L δ (S i)) δ where
  H X := δ * price L X
  mono _ _ h := mul_le_mul_of_nonneg_left (price_mono L h) hp.le
  scale := δ
  nonneg := hp.le
  on_target t := by
    rw [price_target,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : Cross L (S i) <;> simp [spanPrice,h,mul_comm]
  on_supply x k := by
    rw [price_supply L S hc,sum_formula L S x hp,mul_add,mul_comm δ (k:ℝ)]

def crossingFlat (S : I → Finset ι) (L : Finset ι)
    (all : ∀ i, Cross L (S i)) (hp : 0 < δ) : Flat S (fun _ => δ) δ := by
  have proper : Cross L univ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := all i
    exact ⟨⟨a,mem_univ _,ha⟩,b,mem_univ _,hb⟩
  have hw : (fun i => spanPrice L δ (S i)) = fun _ => δ := funext fun i => if_pos (all i)
  exact hw ▸ cutFlat S L proper hp

#print axioms cutFlat
#print axioms crossingFlat
end ATG.Geo
