import LiftCore
import ModProduct

/-! A single label shared by every site. The supply carries an independent
common selector. Fixing a distinguished site and reading the same word at
all other sites exposes a square identity matrix on every tensor power. -/
noncomputable section
namespace ATG.Lift.Shared
open ATG.ModOrder ATG.Precision Finset

def sites (ι : Type) [Fintype ι] : Unit → Finset ι := fun _ => univ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def targetEquiv (t : Unit → ℕ) (i : ι) : (target (sites ι) t).axis i ≃ Fin (2^t ()) where
  toFun z := z () (mem_univ i)
  invFun a := fun _ _ => a
  left_inv z := by funext p _; cases p; rfl
  right_inv _ := rfl

def supplyEquiv (x : Unit → ℕ) (k : ℕ) (i : ι) :
    (supply (sites ι) x k).axis i ≃ Fin (2^k) × Fin (2^x ()) where
  toFun z := (z.1, match z.2 with | ⟨(),r⟩ => r (mem_univ i))
  invFun a := (a.1, ⟨(), fun _ => a.2⟩)
  left_inv z := by
    rcases z with ⟨j,⟨⟨⟩,r⟩⟩
    rfl
  right_inv _ := rfl

theorem supply_entry (x : Unit → ℕ) (k : ℕ) (z : Key (supply (sites ι) x k).axis) :
    (supply (sites ι) x k).entries z =
      if (∃ a, ∀ i, supplyEquiv x k i (z i) = a) then 1 else 0 := by
  classical
  have eq : (∃ (j : Fin (2^k)) (p : Unit) (v : Fin (2^x p)),
        ∀ i, z i = (j, ⟨p, fun _ => v⟩)) ↔
      ∃ a, ∀ i, supplyEquiv x k i (z i) = a := by
    constructor
    · rintro ⟨j,⟨⟩,v,h⟩
      refine ⟨(j,v),fun i => ?_⟩
      rw [h i]
      rfl
    · rintro ⟨a,h⟩
      refine ⟨a.1,(),a.2,fun i => ?_⟩
      exact (supplyEquiv x k i).injective (h i)
  dsimp only [supply]
  split <;> rename_i hz
  · exact (if_pos (eq.mp hz)).symm
  · exact (if_neg (mt eq.mpr hz)).symm

variable [Nontrivial ι]

theorem target_entry (t : Unit → ℕ) (z : Key (target (sites ι) t).axis) :
    (target (sites ι) t).entries z =
      if (∃ a, ∀ i, targetEquiv t i (z i) = a) then 1 else 0 := by
  classical
  have eq : Agree (sites ι) (fun i => 2^t i) z ↔
      ∃ a, ∀ i, targetEquiv t i (z i) = a := by
    constructor
    · obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      exact fun h => ⟨targetEquiv t i₀ (z i₀),fun i => h () i i₀ (mem_univ _) (mem_univ _)⟩
    · rintro ⟨a,h⟩ p i j hi hj
      cases p
      exact (h i).trans (h j).symm
  change (if Agree (sites ι) (fun i => 2^t i) z then (1:ℚ) else 0) = _
  simp only [eq]

theorem fits {t x : Unit → ℕ} {k : ℕ} (ht : t () ≤ x () + k) :
    target (sites ι) t ≤ supply (sites ι) x k := by
  have size : Fintype.card (Fin (2^t ())) ≤ Fintype.card (Fin (2^k) × Fin (2^x ())) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add, add_comm k]
    exact Nat.pow_le_pow_right (by decide) ht
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le size
  refine Rel.reindex (supply (sites ι) x k).dyadic (fun i u =>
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

def read (t : Unit → ℕ) (n : ℕ) (i : ι) (u : Fin n → Fin (2^t ())) :
    Axis (target (sites ι) t).axis n i :=
  fun j => (targetEquiv t i).symm (u j)

theorem entry (i₀ : ι) (t : Unit → ℕ) (n : ℕ) (u v : Fin n → Fin (2^t ())) :
    power (target (sites ι) t).entries n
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
end ATG.Lift.Shared
