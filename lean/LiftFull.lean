import LiftCore
import ModProduct

/-! Every label is shared across the full site set. The target alphabet
is a product and the supply alphabet is a sum with a selector. Fixing a
distinguished site and reading the same word at all other sites
exposes a square identity matrix on every tensor power. -/
noncomputable section
namespace ATG.Lift.Full
open ATG.ModOrder ATG.Precision Finset

def sites (ι I : Type) [Fintype ι] : I → Finset ι := fun _ => univ

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

def targetEquiv (t : I → ℕ) (i : ι) :
    (target (sites ι I) t).axis i ≃ ((p : I) → Fin (2^t p)) where
  toFun z p := z p (mem_univ i)
  invFun a p _ := a p
  left_inv _ := rfl
  right_inv _ := rfl

def supplyEquiv (x : I → ℕ) (k : ℕ) (i : ι) :
    (supply (sites ι I) x k).axis i ≃ Fin (2^k) × (Σ p : I, Fin (2^x p)) where
  toFun z := (z.1, ⟨z.2.1,z.2.2 (mem_univ i)⟩)
  invFun a := (a.1, ⟨a.2.1,fun _ => a.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem supply_entry (x : I → ℕ) (k : ℕ) (z : Key (supply (sites ι I) x k).axis) :
    (supply (sites ι I) x k).entries z =
      if (∃ a, ∀ i, supplyEquiv x k i (z i) = a) then 1 else 0 := by
  classical
  have eq : (∃ (j : Fin (2^k)) (p : I) (v : Fin (2^x p)),
        ∀ i, z i = (j, ⟨p, fun _ => v⟩)) ↔
      ∃ a, ∀ i, supplyEquiv x k i (z i) = a := by
    constructor
    · rintro ⟨j,p,v,h⟩
      refine ⟨(j,⟨p,v⟩),fun i => ?_⟩
      rw [h i]
      rfl
    · rintro ⟨a,h⟩
      refine ⟨a.1,a.2.1,a.2.2,fun i => ?_⟩
      exact (supplyEquiv x k i).injective (h i)
  dsimp only [supply]
  split <;> rename_i hz
  · exact (if_pos (eq.mp hz)).symm
  · exact (if_neg (mt eq.mpr hz)).symm

variable [Nontrivial ι]

theorem target_entry (t : I → ℕ) (z : Key (target (sites ι I) t).axis) :
    (target (sites ι I) t).entries z =
      if (∃ a, ∀ i, targetEquiv t i (z i) = a) then 1 else 0 := by
  classical
  have eq : Agree (sites ι I) (fun i => 2^t i) z ↔
      ∃ a, ∀ i, targetEquiv t i (z i) = a := by
    constructor
    · obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      exact fun h => ⟨targetEquiv t i₀ (z i₀),fun i =>
        funext fun p => h p i i₀ (mem_univ _) (mem_univ _)⟩
    · rintro ⟨a,h⟩ p i j hi hj
      exact congrFun ((h i).trans (h j).symm) p
  change (if Agree (sites ι I) (fun i => 2^t i) z then (1:ℚ) else 0) = _
  simp only [eq]

theorem fits {t x : I → ℕ} {k : ℕ}
    (ht : (∏ i, 2^(t i)) ≤ (2:ℕ)^k * ∑ i, 2^(x i)) :
    target (sites ι I) t ≤ supply (sites ι I) x k := by
  have size : Fintype.card ((p : I) → Fin (2^t p)) ≤
      Fintype.card (Fin (2^k) × (Σ p : I, Fin (2^x p))) := by
    simpa only [Fintype.card_pi,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin] using ht
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le size
  refine Rel.reindex (supply (sites ι I) x k).dyadic (fun i u =>
    (supplyEquiv x k i).symm (pack (targetEquiv t i u))) ?_
  intro z
  rw [target_entry,supply_entry]
  simp only [Equiv.apply_symm_apply]
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have eq : (∃ a, ∀ i, targetEquiv t i (z i) = a) ↔
      ∃ b, ∀ i, pack (targetEquiv t i (z i)) = b := by
    constructor
    · rintro ⟨a,h⟩
      exact ⟨pack a,fun i => congrArg pack (h i)⟩
    · rintro ⟨b,h⟩
      exact ⟨targetEquiv t i₀ (z i₀), fun i => pack.injective ((h i).trans (h i₀).symm)⟩
  simp only [eq]

def read (t : I → ℕ) (n : ℕ) (i : ι) (u : Fin n → (p : I) → Fin (2^t p)) :
    Axis (target (sites ι I) t).axis n i :=
  fun j => (targetEquiv t i).symm (u j)

theorem entry (i₀ : ι) (t : I → ℕ) (n : ℕ) (u v : Fin n → (p : I) → Fin (2^t p)) :
    power (target (sites ι I) t).entries n
      (fun i => if i = i₀ then read t n i u else read t n i v) =
      if u = v then 1 else 0 := by
  unfold power
  split
  · subst v
    refine prod_eq_one fun j _ => ?_
    rw [target_entry, if_pos]
    exact ⟨u j, fun i => by simp [read]⟩
  · rename_i ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    refine prod_eq_zero (mem_univ j) ?_
    rw [target_entry,if_neg]
    rintro ⟨a,h⟩
    obtain ⟨i,hi⟩ := exists_ne i₀
    exact hj ((show u j = a by simpa [read] using h i₀).trans
      (show v j = a by simpa [read,hi] using h i).symm)

#print axioms target_entry
#print axioms supply_entry
#print axioms fits
#print axioms entry
end ATG.Lift.Full
