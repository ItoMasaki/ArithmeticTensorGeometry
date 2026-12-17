import LiftSelector
import PrecisionBudget

/-! Tensor a comparison with a common b-bit label. On the target it is
a new full-support label. On the supply it chooses one of 2^b identical
copies of every original branch, leaving a spare full-support branch. -/
noncomputable section
namespace ATG.Precision.Replicate
open ATG.ModOrder ATG.Lift Finset
open scoped Classical

abbrev Menu (I : Type) (b : ℕ) := Option (Fin (2^b) × I)

variable {ι I : Type}

def weights (w : I → ℝ) (δ : ℝ) (b : ℕ) : Menu I b → ℝ
  | none => δ
  | some a => w a.2

def capacities (x : I → ℕ) (b : ℕ) : Menu I b → ℕ
  | none => 0
  | some a => x a.2

def demands (t : I → ℕ) (b : ℕ) : Menu I b → ℕ
  | none => b
  | some a => if a.1 = 0 then t a.2 else 0

variable [Fintype ι]

def supports (S : I → Finset ι) (b : ℕ) : Menu I b → Finset ι
  | none => univ
  | some a => S a.2

private def Identical {b : ℕ} (y : ι → Fin (2^b)) : Prop := ∃ v, ∀ i, y i = v

private theorem and_indicator (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P ∧ Q then (1:ℚ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p,q]

private def shared (ι : Type) (b : ℕ) : Based ι where
  axis := fun _ => Fin (2^b)
  entries z := if Identical (b := b) z then 1 else 0
  dyadic := by
    refine ⟨0,fun z => ?_⟩
    dsimp only
    split
    · exact Height.one _
    · exact Height.zero _

variable [DecidableEq ι] [Nonempty ι] [Fintype I]

private def copyTag (S : I → Finset ι) (x : I → ℕ) (k b : ℕ) (i : ι)
    (u : SupplyAxis S x k i × Fin (2^b)) :
    SupplyAxis (supports S b) (capacities x b) k i :=
  (u.1.1,⟨some (u.2,u.1.2.1),u.1.2.2⟩)

omit [DecidableEq ι] [Nonempty ι] [Fintype I] in
private theorem copyTag_inj (S : I → Finset ι) (x : I → ℕ) (k b : ℕ) (i : ι) :
    Function.Injective (copyTag S x k b i) := by
  rintro ⟨⟨s,⟨p,v⟩⟩,d⟩ ⟨⟨s',⟨p',v'⟩⟩,d'⟩ eq
  have hs : s = s' := congrArg Prod.fst eq
  have pair : (d,p) = (d',p') := Option.some.inj (congrArg (fun z => z.2.1) eq)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have hv : v = v' := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd eq)).2
  rw [hs,hv]

private theorem copy_supply (S : I → Finset ι) (x : I → ℕ) (k b : ℕ) :
    (supply S x k).tensor (shared ι b) ≤ supply (supports S b) (capacities x b) k := by
  apply Rel.reindex (supply (supports S b) (capacities x b) k).dyadic (copyTag S x k b)
  intro z
  let y : Key (SupplyAxis S x k) := fun i => (z i).1
  let u := fun i => copyTag S x k b i (z i)
  have eq : UniformWord (supports S b) (capacities x b) k u ↔
      UniformWord S x k y ∧ Identical (b := b) (fun i => (z i).2) := by
    constructor
    · rintro ⟨s,p,v,h⟩
      obtain ⟨o⟩ := ‹Nonempty ι›
      have hp : some ((z o).2,(y o).2.1) = p := congrArg (fun v => v.2.1) (h o)
      subst p
      have read (i : ι) : z i = ((s,⟨(y o).2.1,fun _ => v⟩),(z o).2) :=
        copyTag_inj S x k b i (h i)
      exact ⟨⟨s,(y o).2.1,v,fun i => congrArg Prod.fst (read i)⟩,
        ⟨(z o).2,fun i => congrArg Prod.snd (read i)⟩⟩
    rintro ⟨⟨s,p,v,h⟩,d,hd⟩
    refine ⟨s,some (d,p),v,fun i => ?_⟩
    have hz : z i = ((s,⟨p,fun _ => v⟩),d) := Prod.ext (h i) (hd i)
    exact congrArg (copyTag S x k b i) hz
  change (supply S x k).entries y * (if Identical (b := b) (fun i => (z i).2) then 1 else 0) =
    (supply (supports S b) (capacities x b) k).entries u
  rw [supply_entry,supply_entry,eq,and_indicator]

variable [DecidableEq I]

private theorem copy_target (S : I → Finset ι) (t : I → ℕ) (b : ℕ) :
    target (supports S b) (demands t b) ≤ (target S t).tensor (shared ι b) := by
  let splitAt (i : ι) (v : (target (supports S b) (demands t b)).axis i) :
      (target S t).axis i × Fin (2^b) :=
    (fun p hp => Fin.cast (by simp [demands]) (v (some (0,p)) hp),v none (mem_univ i))
  apply Rel.reindex ((target S t).tensor (shared ι b)).dyadic splitAt
  intro z
  let y : Key (target S t).axis := fun i => (splitAt i (z i)).1
  let d := fun i => (splitAt i (z i)).2
  have eq : Agree (supports S b) (fun p => 2^demands t b p) z ↔
      Agree S (fun p => 2^t p) y ∧ Identical (b := b) d := by
    constructor
    · intro a
      obtain ⟨o⟩ := ‹Nonempty ι›
      exact ⟨fun p i j hi hj => congrArg (Fin.cast (by simp [demands])) (a (some (0,p)) i j hi hj),
        d o,fun i => a none i o (mem_univ _) (mem_univ _)⟩
    rintro ⟨a,v,hv⟩ (_|⟨s,p⟩) i j hi hj
    · exact (hv i).trans (hv j).symm
    by_cases hs : s = 0
    · subst s
      exact Fin.ext (congrArg Fin.val (a p i j hi hj))
    haveI : Subsingleton (Fin (2^demands t b (some (s,p)))) := by
      simp only [demands,if_neg hs,pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  change (if Agree (supports S b) (fun p => 2^demands t b p) z then (1:ℚ) else 0) =
    (if Agree S (fun p => 2^t p) y then 1 else 0) * (if Identical (b := b) d then 1 else 0)
  rw [eq,and_indicator]

theorem copies (S : I → Finset ι) (t x : I → ℕ) (k b : ℕ) (rel : target S t ≤ supply S x k) :
    target (supports S b) (demands t b) ≤ supply (supports S b) (capacities x b) k :=
  (copy_target S t b).trans ((Based.tensor_mono rel (le_refl (shared ι b))).trans
    (copy_supply S x k b))

#print axioms copies
end ATG.Precision.Replicate
