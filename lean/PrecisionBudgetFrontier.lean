import PrecisionBudget
import ModProduct

/-! Testing a fixed supply only requires the demands just above the
proposed price. Every violation contains a minimal violating demand
and the corresponding modular restriction survives coordinate selection. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {ι I : Type} [Fintype I] {w : I → ℝ} {Q : ℝ} {t : I → ℕ}

def MinimalExcess (w : I → ℝ) (Q : ℝ) (t : I → ℕ) : Prop :=
  Q < demandCost w t ∧ ∀ i, 0 < t i → demandCost w t ≤ Q + w i

theorem MinimalExcess.le_caps (h : MinimalExcess w Q t) (hw : ∀ i, 0 < w i)
    (hQ : 0 ≤ Q) (i : I) : t i ≤ budgetCaps w Q i + 1 := by
  by_cases hi : t i = 0
  · simp [hi]
  have bound : (t i : ℝ) * w i ≤ Q + w i :=
    (single_le_sum (f := fun j => (t j : ℝ) * w j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le) (mem_univ i)).trans
        (h.2 i (Nat.pos_of_ne_zero hi))
  have sub : ((t i - 1 : ℕ) : ℝ) * w i ≤ Q := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi),Nat.cast_one,sub_mul,one_mul]
    exact sub_le_iff_le_add.mpr bound
  exact Nat.sub_le_iff_le_add.mp ((Nat.le_floor_iff (div_nonneg hQ (hw i).le)).mpr
    ((le_div_iff₀ (hw i)).mpr sub))

private def demandBox (u : I → ℕ) : Finset (I → ℕ) := by
  classical
  exact univ.image fun v : (i : I) → Fin (u i + 1) => fun i => (v i).val

private theorem mem_demandBox {u : I → ℕ} : t ∈ demandBox u ↔ t ≤ u := by
  classical
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact fun i => Nat.lt_succ_iff.mp (v i).isLt
  intro h
  exact mem_image.mpr ⟨fun i => ⟨t i,Nat.lt_succ_iff.mpr (h i)⟩,mem_univ _,rfl⟩

theorem MinimalExcess.finite (hw : ∀ i, 0 < w i) (hQ : 0 ≤ Q) :
    {t | MinimalExcess w Q t}.Finite := by
  refine (demandBox (fun i => budgetCaps w Q i + 1)).finite_toSet.subset ?_
  intro t ht
  exact mem_demandBox.mpr (MinimalExcess.le_caps ht hw hQ)

theorem exists_minimal_excess (hw : ∀ i, 0 < w i) (bad : Q < demandCost w t) :
    ∃ u ≤ t, MinimalExcess w Q u := by
  classical
  let U := (demandBox t).filter (fun u => Q < demandCost w u)
  have mem {u : I → ℕ} : u ∈ U ↔ u ≤ t ∧ Q < demandCost w u := by
    simp only [U,mem_filter,mem_demandBox]
  obtain ⟨u,hu,least⟩ := exists_min_image U (demandCost w) ⟨t,mem.mpr ⟨le_rfl,bad⟩⟩
  obtain ⟨sub,excess⟩ := mem.mp hu
  refine ⟨u,sub,excess,?_⟩
  intro i hi
  let v (j : I) := if j = i then u j - 1 else u j
  have small : v ≤ u := by
    intro j
    unfold v
    split
    · exact Nat.sub_le _ _
    · exact le_rfl
  have remove : demandCost w u = demandCost w v + w i := by
    have one (j : I) : (u j : ℝ) * w j =
        (v j : ℝ) * w j + if j = i then w j else 0 := by
      by_cases hj : j = i
      · subst j
        simp only [v,if_true,Nat.cast_sub hi,Nat.cast_one,sub_mul,one_mul,sub_add_cancel]
      simp [v,hj]
    simp only [demandCost,one,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  apply le_of_not_gt
  intro h
  have lower := least v (mem.mpr ⟨small.trans sub,by linarith only [remove,h]⟩)
  linarith only [lower,remove,hw i]

variable [Fintype ι] [DecidableEq ι] [DecidableEq I]

theorem target_bits_mono (S : I → Finset ι) (t u : I → ℕ) (h : ∀ i, t i ≤ u i) :
    target S t ≤ target S u := by
  classical
  let e (p : I) : Fin (2^t p) → Fin (2^u p) :=
    Fin.castLE (Nat.pow_le_pow_right (by decide) (h p))
  apply Rel.reindex (target S u).dyadic (fun _ x p hp => e p (x p hp))
  intro x
  simp only [target,labels]
  apply if_congr _ rfl rfl
  constructor
  · intro agree p i j hi hj
    exact congrArg (e p) (agree p i j hi hj)
  intro agree p i j hi hj
  exact Fin.ext (congrArg (@Fin.val (2^u p)) (agree p i j hi hj))

theorem demand_test_iff_frontier (S : I → Finset ι) (hw : ∀ i, 0 < w i) (Q : ℝ)
    (x : I → ℕ) (k : ℕ) :
    (∀ t, target S t ≤ supply S x k → demandCost w t ≤ Q) ↔
    ∀ t, MinimalExcess w Q t → ¬ target S t ≤ supply S x k := by
  constructor
  · exact fun h t ht rel => (not_le.mpr ht.1) (h t rel)
  intro h t rel
  apply le_of_not_gt
  intro bad
  obtain ⟨u,hu,frontier⟩ := exists_minimal_excess hw bad
  exact h u frontier ((target_bits_mono S u t hu).trans rel)

#print axioms MinimalExcess.le_caps
#print axioms MinimalExcess.finite
#print axioms exists_minimal_excess
#print axioms target_bits_mono
#print axioms demand_test_iff_frontier
end ATG.Precision
