import GeoJensen

/-! For the prescribed scale equal to total width the only remaining
comparisons are those with a supply on the right. For every other
tensor, cap its weighted cut value by the infimum of the prices of
the supplies from which it can be obtained. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.ModOrder ATG.Precision Finset Real

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I] (P : Cuts ι) (S : I → Finset ι)

def quoteSupply (x : I → ℕ) (k : ℕ) : ℝ :=
  sumPrice (fun i => width P.w (S i)) x (width P.w univ) + k * width P.w univ

def TargetTest : Prop :=
  ∀ t x k, target S t ≤ supply S x k →
    ∑ i, (t i : ℝ) * width P.w (S i) ≤ P.quoteSupply S x k

def SupplyTest : Prop :=
  ∀ x k y j, supply S x k ≤ supply S y j → P.quoteSupply S x k ≤ P.quoteSupply S y j

def offers (X : Based ι) : Set ℝ :=
  {p | p = P.value X ∨ ∃ x k, X ≤ supply S x k ∧ p = P.quoteSupply S x k}

def adjusted (X : Based ι) := sInf (P.offers S X)

variable {P S}
omit [Nonempty ι] [DecidableEq ι] [DecidableEq I] in
theorem quote_nonneg (hp : 0 < width P.w univ) (x : I → ℕ) (k : ℕ) :
    0 ≤ P.quoteSupply S x k := by
  have one : 1 ≤ ∑ i, (2:ℝ)^((x i:ℝ) * width P.w (S i) / width P.w univ) := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hw := width_nonneg _ P.nn (S i)
    exact (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
      (show 0 ≤ (x i:ℝ) * width P.w (S i) / width P.w univ by positivity)).trans
        (single_le_sum (f := fun j => (2:ℝ)^((x j:ℝ) * width P.w (S j) / width P.w univ))
          (fun _ _ => by positivity) (mem_univ i))
  rw [quoteSupply,sumPrice,if_neg hp.ne']
  exact add_nonneg (mul_nonneg hp.le (div_nonneg (log_nonneg one)
    (log_pos (by norm_num : (1:ℝ) < 2)).le)) (by positivity)

omit [DecidableEq I] [Nonempty ι] in
theorem bounded (hp : 0 < width P.w univ) (S : I → Finset ι) (X : Based ι) :
    BddBelow (P.offers S X) := by
  refine ⟨0,fun p h => ?_⟩
  rcases h with rfl|⟨x,k,_,rfl⟩
  · exact P.nonnegative X
  · exact quote_nonneg hp x k

omit [DecidableEq I] in
theorem adjusted_mono (hp : 0 < width P.w univ) (S : I → Finset ι) :
    Monotone (P.adjusted S) := by
  intro X Y h
  have lo {a : ℝ} (ha : a ∈ P.offers S X) := csInf_le (bounded hp S X) ha
  apply le_csInf (show (P.offers S Y).Nonempty from ⟨_,Or.inl rfl⟩)
  rintro p (rfl|⟨x,k,rel,rfl⟩)
  · exact (lo (a := P.value X) (Or.inl rfl)).trans (P.mono h)
  · exact lo (Or.inr ⟨x,k,h.trans rel,rfl⟩)

def complete (hp : 0 < width P.w univ) (ht : P.TargetTest S) (hs : P.SupplyTest S) :
    Flat S (fun i => width P.w (S i)) (width P.w univ) where
  H := P.adjusted S
  mono := adjusted_mono hp S
  scale := width P.w univ
  nonneg := hp.le
  on_target t := by
    rw [← P.labels_value S t]
    refine le_antisymm (csInf_le (bounded hp S _) (Or.inl rfl))
      (le_csInf (show (P.offers S (target S t)).Nonempty from ⟨_,Or.inl rfl⟩) ?_)
    rintro p (rfl|⟨x,k,rel,rfl⟩)
    · exact le_rfl
    · rw [P.labels_value]
      exact ht t x k rel
  on_supply x k := by
    change P.adjusted S _ = P.quoteSupply S x k
    refine le_antisymm (csInf_le (bounded hp S _) (Or.inr ⟨x,k,le_rfl,rfl⟩))
      (le_csInf (show (P.offers S (supply S x k)).Nonempty from ⟨_,Or.inl rfl⟩) ?_)
    rintro p (rfl|⟨y,j,rel,rfl⟩)
    · rw [P.supply_value]
      exact add_le_add (P.branch_lower S x hp) le_rfl
    · exact hs x k y j rel

theorem flat_iff (hp : 0 < width P.w univ) :
    (∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ), F.scale = width P.w univ) ↔
      P.TargetTest S ∧ P.SupplyTest S := by
  constructor
  · rintro ⟨F,eq⟩
    constructor
    · intro t x k rel
      simpa only [F.on_target,F.on_supply,eq,quoteSupply] using F.mono rel
    · intro x k y j rel
      simpa only [F.on_supply,eq,quoteSupply] using F.mono rel
  · rintro ⟨ht,hs⟩
    exact ⟨complete hp ht hs,rfl⟩

#print axioms flat_iff
end ATG.Geo.Cuts
