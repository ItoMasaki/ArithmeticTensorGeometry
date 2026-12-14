import LiftBudgetDigits
import LiftBudgetBlock
import LiftSharedGroups

noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset

theorem radix_bits (D : ℕ) : (D : ℝ) ≤ 2^D := by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {D H W m b l k : ℕ}

def Fits (Y : Tensor B) (s : Finset (Fin b)) (D l k : ℕ) (e : ℤ) (f : Out A b → ℤ) : Prop :=
  Cost Y s (fun x => (f x : ℝ)) (2^(l+s.card)) D ∧
    ((∀ x, f x = 0) ∨ e ≤ ((k*(s.card+1) : ℕ) : ℤ))

def Source (Y : Tensor B) (s : Finset (Fin b)) (f : Out A b → ℝ)
    (D H W l k : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (F : Local ℝ (Axis A s.card) (Axis B s.card) J)
    (y : Out B s.card → ℤ),
    Fintype.card J ≤ 2^(l+s.card) ∧
    (∀ i j x z, |F i j x z| ≤ (D : ℝ)^(k*(s.card+1))) ∧
    (∀ z, power Y s.card z = (y z : ℚ)) ∧
    (∑ j : J × Out B s.card, |y j.2|) ≤ W ∧
    (∀ i j x z, |F i j x z| ≤ (D : ℝ)^H) ∧
    ∀ x, runK F (power Y s.card) (pick s x) = f x

theorem roundBlock {Y : Tensor B} {s : Finset (Fin b)} {f : Out A b → ℝ}
    (hd : 2 ≤ D) (m : ℕ) (cert : Source Y s f D H W l k) :
    ∃ v : Out A b → (ι → Fin m) → ℤ, (∀ x, PlaneOK ι D H W m (f x) (v x)) ∧
      ∀ p, Fits Y s D l (Fintype.card ι*k) (exponent H p) (fun x => v x p) := by
  obtain ⟨J,inst,F,y,count,small,grid,hw,hF,eq⟩ := cert
  let T := Σ i : ι, J × Axis A s.card i × Axis B s.card i
  let val : T → ℝ := fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2
  let idx := fun (x : Out A s.card) (j : J × Out B s.card) (i : ι) =>
    (⟨i,j.1,x i,j.2 i⟩ : T)
  let w : J × Out B s.card → ℤ := fun j => y j.2
  obtain ⟨a,ha,hg⟩ := Leading.groups (ι := ι) (J := J × Out B s.card)
    (H := H) hd m val (fun _ => hF _ _ _ _) (fun _ => small _ _ _ _) W
  refine ⟨fun x => plane w (idx (pick s x)) a,?_,?_⟩
  · intro x
    have id : f x = contract w (idx (pick s x)) val := by
      rw [← eq x,runK,contract,Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
      rw [grid,Rat.cast_intCast,mul_comm]
    rw [id]
    exact (hg w _ hw).1
  · intro p
    let G : Local ℝ (Axis A s.card) (Axis B s.card) J :=
      fun i j x z => (a ⟨i,j,x,z⟩ (p i) : ℝ)
    refine ⟨?_,?_⟩
    swap
    · by_cases h : ∀ x, plane w (idx (pick s x)) a p = 0
      · exact Or.inl h
      push_neg at h
      obtain ⟨x,hx⟩ := h
      right
      have z := (hg w (idx (pick s x)) hw).2 p hx
      simpa [mul_assoc] using z
    refine ⟨runK G (power Y s.card),
      ⟨J,inst,G,count,?_,rfl⟩,?_⟩
    · intro i j x z
      rw [Real.norm_eq_abs]
      apply le_trans _ (radix_bits D)
      unfold G
      exact_mod_cast ha (⟨i,j,x,z⟩ : T) (p i)
    · intro x
      dsimp only
      rw [runK,plane,Fintype.sum_prod_type,Int.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Int.cast_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [grid,Rat.cast_intCast,Int.cast_mul,Int.cast_prod,mul_comm]


variable [Nonempty ι]

theorem prepare {Y : Tensor B} (hd : 2 ≤ D) (hw : 1 ≤ W) (m : ℕ)
    (a : Fin b → Key A → ℝ)
    (bound : ∀ t q x, |signedGroup a t q x| ≤ (D : ℝ)^H)
    (blocks : ∀ t q, Disjoint t q → Source Y (t ∪ q) (signedGroup a t q) D H W l k) :
    ∃ v : Out A b → Values (Fin b) (ι → Fin m),
      (∀ x t q, PlaneOK ι D H W m (signedGroup a t q x) (v x t q)) ∧
      ∀ t q, Disjoint t q → ∀ p, Fits Y (t ∪ q) D l (Fintype.card ι*k) (exponent H p) (fun x => v x t q p) := by
  have pair (t q : Finset (Fin b)) :
      ∃ v : Out A b → (ι → Fin m) → ℤ,
        (∀ x, PlaneOK ι D H W m (signedGroup a t q x) (v x)) ∧
        (Disjoint t q → ∀ p, Fits Y (t ∪ q) D l (Fintype.card ι*k) (exponent H p) (fun x => v x p)) := by
    by_cases dis : Disjoint t q
    · obtain ⟨v,hv,rep⟩ := roundBlock hd m (blocks t q dis)
      exact ⟨v,hv,fun _ => rep⟩
    choose v hv using fun x => unused (ι := ι) hd hw m _ (bound t q x)
    exact ⟨v,hv,fun h => (dis h).elim⟩
  choose v hv rep using pair
  exact ⟨fun x t q => v t q x,fun x t q => hv t q x,rep⟩

#print axioms prepare
end ATG.Shared.Budgeted
