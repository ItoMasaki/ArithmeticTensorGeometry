import LiftObstruction
import LiftFull
import LiftFullGrowth

/-! The dimension inequality is necessary for modular comparison of
shared binary labels. Only the common words of the supply contribute
to each restriction, including when the selector itself is nontrivial. -/
noncomputable section
namespace ATG.Lift.Full
open ATG.ModOrder ATG.Precision Filter Finset

variable {I : Type}

private abbrev Words (x : I → ℕ) (k n : ℕ) :=
  Fin n → Fin (2^k) × (Σ p : I, Fin (2^x p))

variable {ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι]

private def common (x : I → ℕ) (k n : ℕ) (w : Words x k n) :
    Key (Axis (supply (sites ι I) x k).axis n) :=
  fun i j => (supplyEquiv x k i).symm (w j)

private theorem common_inj (i₀ : ι) (x : I → ℕ) (k n : ℕ) :
    Function.Injective (common (ι := ι) x k n) := by
  intro u v eq
  funext j
  exact (supplyEquiv x k i₀).symm.injective (congrFun (congrFun eq i₀) j)

variable [DecidableEq I]

private theorem common_unit (x : I → ℕ) (k n : ℕ) (w : Words x k n) :
    power (supply (sites ι I) x k).entries n (common x k n w) = 1 := by
  apply prod_eq_one
  intro j _
  rw [supply_entry]
  exact if_pos ⟨w j, fun i => (supplyEquiv x k i).apply_symm_apply _⟩

private theorem common_off (x : I → ℕ) (k n : ℕ)
    (y : Key (Axis (supply (sites ι I) x k).axis n)) (hy : y ∉ Set.range (common x k n)) :
    power (supply (sites ι I) x k).entries n y = 0 := by
  by_contra ne
  apply hy
  have agrees (j : Fin n) : ∃ a, ∀ i, supplyEquiv x k i (y i j) = a := by
    have nz := prod_ne_zero_iff.mp ne j (mem_univ _)
    rw [supply_entry] at nz
    exact of_not_not (fun bad => nz (if_neg bad))
  choose a ha using agrees
  exact ⟨a,funext fun i => funext fun j => (supplyEquiv x k i).symm_apply_eq.mpr (ha j i).symm⟩

variable [Nontrivial ι]

/-- Compress the restriction to a matrix cut. Each copy contributes
only one rank-one term per common word. -/
theorem word_bound {t x : I → ℕ} {k n K r : ℕ} (hn : 0 < n)
    (test : Test (target (sites ι I) t).entries (supply (sites ι I) x k).entries
      r (2+∑ i, t i) K n) :
    ∃ j : ℕ, j^r ≤ 2^n ∧
      (∏ i, (2:ℕ)^(t i))^n ≤ 4*(2+2*(Fintype.card ι*K)*n)*(j*(2^k * ∑ i, 2^(x i))^n) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let Y := supply (sites ι I) x k
  obtain ⟨J,_,f,copies,bound,acc⟩ := test
  let α := Fin n → (i : I) → Fin (2^t i)
  let F : α → J × Words x k n → ℚ :=
    fun u p => ∏ i, if i = i₀ then f i p.1 (read t n i u) (common x k n p.2 i) else 1
  let G : α → J × Words x k n → ℚ :=
    fun v p => ∏ i, if i = i₀ then 1 else f i p.1 (read t n i v) (common x k n p.2 i)
  have exact_run (u v : α) :
      run f (power Y.entries n) (fun i => if i = i₀ then read t n i u else read t n i v) =
        ∑ p, F u p * G v p := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    symm
    apply Fintype.sum_of_injective _ (common_inj i₀ x k n)
    · intro y hy
      rw [common_off x k n y hy, mul_zero]
    · intro w
      rw [common_unit, mul_one]
      unfold F G
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀ <;> simp [hi]
  have near (u v : α) : Close ((2+∑ i, t i)*n) (if u = v then 1 else 0) (∑ p, F u p * G v p) := by
    rw [← exact_run, ← entry i₀ t n u v]
    exact acc _
  have dim : Fintype.card α = (∏ i, (2:ℕ)^(t i))^n := by
    simp only [α,Fintype.card_fun,Fintype.card_pi,Fintype.card_fin]
  have tiny : 4*Fintype.card α ≤ 2^((2+∑ i, t i)*n) := by
    rw [dim, prod_pow_eq_pow_sum, ← pow_mul, show 4 = 2^2 by decide, ← pow_add, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hf (u p) : Height (Fintype.card ι*(K*n)) (F u p) := by
    apply Height.prod
    intro i
    split
    · exact bound _ _ _ _
    · exact Height.one _
  have hg (v p) : Height (Fintype.card ι*(K*n)) (G v p) := by
    apply Height.prod
    intro i
    split
    · exact Height.one _
    · exact bound _ _ _ _
  have size := Pair.factor_bound (Nat.mul_pos (by omega) hn) tiny F G hf hg near
  have source : Fintype.card (Words x k n) = ((2:ℕ)^k * ∑ i, 2^(x i))^n := by
    simp only [Words,Fintype.card_fun,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin]
  rw [dim,← two_mul,← mul_assoc (Fintype.card ι), ← mul_assoc, Fintype.card_prod, source] at size
  exact ⟨Fintype.card J,copies,size⟩

/-- For finite alphabets shared across every site, modular comparison
agrees exactly with the inequality on alphabet sizes. -/
theorem le_iff {t x : I → ℕ} {k : ℕ} :
    target (sites ι I) t ≤ supply (sites ι I) x k ↔
      (∏ i, (2 : ℕ)^(t i)) ≤ 2^k * ∑ i, 2^(x i) := by
  refine ⟨fun rel => ?_, fits⟩
  change Rel (target (sites ι I) t).entries (supply (sites ι I) x k).entries at rel
  apply growth_copies
  intro r hr
  obtain ⟨K,hK⟩ := rel.2.2 r hr (2 + ∑ i, t i) (by omega)
  refine ⟨2*(Fintype.card ι*K),?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with n test hn
  exact word_bound (ι := ι) (t := t) (x := x) (k := k) hn test

#print axioms word_bound
#print axioms le_iff
end ATG.Lift.Full
