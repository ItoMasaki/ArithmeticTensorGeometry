import LiftTailWide
import LiftAssembly

/-! Transport the packed real restrictions to the path interface.
Only the first stopping index of each slot carries a nonzero restriction.
A single path receives the entire (already bounded) coordinate error. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Precision ATG.Lift Finset

variable {ι I K : Type} [RCLike K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] {S : I → Finset ι} {x : I → ℕ} {A : ι → Type}
    {X : Tensor A} {n b j h M k r c L : ℕ}

omit [Nonempty ι] in
private theorem complexify {B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B}
    {U : Data ℝ A} {a : ℕ} (p : Rep Y U a h) :
    Rep Y (fun u => (U u : K)) a h := by
  obtain ⟨J,inst,F,count,bound,eq⟩ := p
  refine ⟨J,inst,fun i j u v => (F i j u v : K),count,?_,?_⟩
  · intro i j u v
    rw [RCLike.norm_ofReal,← Real.norm_eq_abs]
    exact bound i j u v
  · funext u
    rw [← eq]
    simp [runK,RCLike.ofReal_sum,RCLike.ofReal_prod]

theorem to_expansion (hn : 0 < n)
    (V : Slots b (Branch.generations n h j) (M*n) → Out (Axis A n) b → ℝ)
    {a : ℕ} (size : a^(4*r) ≤ 2^(n*b))
    (rep : ∀ s, Rep (power (power (supply S x 0).entries n) b) (V s) a (L*b))
    (err : ∀ u, ∃ z : ℤ, |(power (power X n) b u : ℝ) -
      ((2:ℝ)^(c*n*b)*z + ∑ s, V s u)| ≤ ((2:ℝ)^((c+(k+2))*n*b))⁻¹) :
    Expansion K X S x n b j h M k r c L := by
  classical
  let U : Paths n b j h M → Data K (Axis A (n*b)) := fun p u =>
    if p.2.2 = 0 then (V (p.1,p.2.1) (chunk A n b u) : K) else 0
  refine ⟨a,U,size,fun p => ?_,fun u => ?_⟩
  · by_cases z : p.2.2 = 0
    · simp only [U,if_pos z]
      exact (complexify (K := K) (rep (p.1,p.2.1)).flatten).mono le_rfl
        (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_left b hn))
    simp only [U,if_neg z]
    exact ⟨Empty,inferInstance,fun _ _ _ _ => 0,by simp,by simp,by funext x; simp [runK]⟩
  · obtain ⟨z,hz⟩ := err (chunk A n b u)
    rw [power_chunk,mul_assoc c,mul_assoc (c+(k+2))] at hz
    let e : ℝ := (power X (n*b) u : ℝ) -
      ((2:ℝ)^(c*(n*b))*z + ∑ s, V s (chunk A n b u))
    let p₀ : Paths n b j h M :=
      (⟨fun _ => 0,by simp⟩,⟨fun _ => ∅,by intro i _ j _ _; exact disjoint_empty_left _,∅,by simp,∅⟩,0)
    refine ⟨z,fun p => if p = p₀ then (e : K) else 0,?_,fun p => ?_⟩
    · have total : ∑ p, U p u = ((∑ s, V s (chunk A n b u) : ℝ) : K) := by
        simp [U,Fintype.sum_prod_type,RCLike.ofReal_sum]
      rw [sum_add_distrib,total,show (∑ p, if p = p₀ then (e : K) else 0) = e by simp]
      simp [e,map_ofNat]
      ring
    · dsimp only
      split
      · rw [RCLike.norm_ofReal]
        exact hz
      rw [norm_zero]
      positivity

#print axioms to_expansion
end ATG.Shared.Budgeted
