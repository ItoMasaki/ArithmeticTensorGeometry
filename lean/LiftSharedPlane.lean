import LiftSharedWhole

/-! Round the site matrices themselves. Plane p has exactly the original
copy type J, and each party reads only its own input and output. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {D H W m b : ℕ}

def ExactBlock (Y : Tensor B) (s : Finset (Fin b)) (f : Out A b → ℝ)
    (D H W : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (F : Local ℝ (Axis A s.card) (Axis B s.card) J)
    (y : Out B s.card → ℤ),
    (∀ z, power Y s.card z = (y z : ℚ)) ∧
    (∑ j : J × Out B s.card, |y j.2|) ≤ W ∧
    (∀ i j x z, |F i j x z| ≤ (D : ℝ)^H) ∧
    ∀ x, runK F (power Y s.card) (pick s x) = f x

def PlaneOK (ι : Type) [Fintype ι] [DecidableEq ι] (D H W m : ℕ)
    (a : ℝ) (v : (ι → Fin m) → ℤ) : Prop :=
  ∃ G : Group D (ι → Fin m) a (Fintype.card ι*m) (Fintype.card ι*H)
    (1+W*(D : ℝ)^Fintype.card ι) (loss D H W (Fintype.card ι) m),
    G.e = exponent H ∧ G.v = v

theorem roundBlock {Y : Tensor B} {s : Finset (Fin b)} {f : Out A b → ℝ}
    (hd : 2 ≤ D) (m : ℕ) (cert : ExactBlock Y s f D H W) :
    ∃ v : Out A b → (ι → Fin m) → ℤ, (∀ x, PlaneOK ι D H W m (f x) (v x)) ∧
      ∀ p, OnBlock Y s (fun x => (v x p : ℝ)) := by
  obtain ⟨J,inst,F,y,grid,hw,hF,eq⟩ := cert
  let T := Σ i : ι, J × Axis A s.card i × Axis B s.card i
  let val : T → ℝ := fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2
  let idx := fun (x : Out A s.card) (j : J × Out B s.card) (i : ι) =>
    (⟨i,j.1,x i,j.2 i⟩ : T)
  let w : J × Out B s.card → ℤ := fun j => y j.2
  obtain ⟨a,ha,hg⟩ := buildGroups (ι := ι) (J := J × Out B s.card)
    (H := H) hd m val (fun _ => hF _ _ _ _) W
  refine ⟨fun x => plane w (idx (pick s x)) a,?_,?_⟩
  · intro x
    have id : f x = contract w (idx (pick s x)) val := by
      rw [← eq x,runK,contract,Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
      rw [grid,Rat.cast_intCast,mul_comm]
    rw [id]
    exact hg w _ hw
  · intro p
    let G : Local ℝ (Axis A s.card) (Axis B s.card) J :=
      fun i j x z => (a ⟨i,j,x,z⟩ (p i) : ℝ)
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D : ℝ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨runK G (power Y s.card),Fintype.card J,k,
      ⟨J,inst,G,le_rfl,?_,rfl⟩,?_⟩
    · intro i j x z
      rw [Real.norm_eq_abs]
      apply le_trans _ hk.le
      unfold G
      exact_mod_cast ha (⟨i,j,x,z⟩ : T) (p i)
    · intro x
      dsimp only
      rw [runK,plane,Fintype.sum_prod_type,Int.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Int.cast_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [grid,Rat.cast_intCast,Int.cast_mul,Int.cast_prod,mul_comm]

#print axioms roundBlock
end ATG.Shared
