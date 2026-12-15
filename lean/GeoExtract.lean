import GeoCut

/-! Extract a product of shared labels together with a global tag from
a power of the supply. The tag selects a word of branch/selector pairs.
The word determines the same reordering of its data at every site. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I : Type} {k n d : ℕ}

def menu [Fintype ι] (S : I → Finset ι) (w : Fin n → I) :
    Option (Fin n) → Finset ι :=
  fun r => Option.elim r univ fun j => S (w j)

def loads (x : I → ℕ) (w : Fin n → I) (d : ℕ) : Option (Fin n) → ℕ :=
  fun r => Option.elim r d fun j => x (w j)

private def Valid (S : I → Finset ι) (x : I → ℕ) (u : Key (SupplyAxis S x k)) : Prop :=
  ∃ (a : Fin (2^k)) (b : I) (v : Fin (2^x b)), ∀ i, u i = (a,⟨b,fun _ => v⟩)

private theorem valid_iff (S : I → Finset ι) (x : I → ℕ) (a : Fin (2^k)) (b : I)
    (u : ∀ i : ι, i ∈ S b → Fin (2^x b)) :
    Valid S x (fun i => (a,⟨b,u i⟩)) ↔
      ∀ i j (hi : i ∈ S b) (hj : j ∈ S b), u i hi = u j hj := by
  constructor
  · rintro ⟨a',b',v,h⟩ i j hi hj
    have same : b = b' := congrArg (fun y => y.2.1) (h i)
    subst b'
    have eq (s : ι) (hs : s ∈ S b) : u s hs = v :=
      congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (h s))).2) hs
    rw [eq i hi,eq j hj]
  · intro h
    by_cases hit : (S b).Nonempty
    · obtain ⟨j,hj⟩ := hit
      exact ⟨a,b,u j hj,fun i => congrArg (fun y => ((a,⟨b,y⟩) : SupplyAxis S x k i))
        (funext fun hi => h i j hi hj)⟩
    · exact ⟨a,b,⟨0,by positivity⟩,fun i => congrArg (fun y => ((a,⟨b,y⟩) : SupplyAxis S x k i))
        (funext fun hi => False.elim (hit ⟨i,hi⟩))⟩

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I]

/-- All sites see the global tag. Agreement on the supply words forces
agreement on the tag, even when a branch has no readers. -/
theorem extract (S : I → Finset ι) (x : I → ℕ) (w : Fin n → I)
    (e : Fin (2^d) ↪ (Fin n → Fin (2^k) × I))
    (ep : ∀ z, ∃ p : Equiv.Perm (Fin n), ∀ j, (e z (p j)).2 = w j) :
    ∃ f : (s : ι) → (target (menu S w) (loads x w d)).axis s →
        Axis (supply S x k).axis n s,
      ∀ u, power (supply S x k).entries n (fun i => f i (u i)) =
        (target (menu S w) (loads x w d)).entries u := by
  classical
  choose p hp using ep
  let A := (target (menu S w) (loads x w d)).axis
  let tag (s : ι) (u : A s) : Fin (2^d) := u none (mem_univ s)
  let f (s : ι) (u : A s) (m : Fin n) : SupplyAxis S x k s :=
    let z := tag s u
    let j := (p z).symm m
    ((e z m).1,⟨w j,u (some j)⟩)
  refine ⟨f,fun u => ?_⟩
  let z (s : ι) := tag s (u s)
  let V (m : Fin n) := Valid S x (fun s => f s (u s) m)
  let D := fun r => 2 ^ loads x w d r
  have key : (∀ m, V m) ↔ Agree (menu S w) D u := by
    have rearrange (t : Fin (2^d)) (same : ∀ s, z s = t) (j : Fin n) :
        V (p t j) ↔ ∀ i l (hi : i ∈ S (w j)) (hl : l ∈ S (w j)),
          u i (some j) hi = u l (some j) hl := by
      have eq (s : ι) : f s (u s) (p t j) = ((e t (p t j)).1,⟨w j,u s (some j)⟩) := by
        dsimp only [f]
        rw [show tag s (u s) = t from same s,Equiv.symm_apply_apply]
      exact (congrArg (Valid S x) (funext eq)).to_iff.trans
        (valid_iff S x _ (w j) (fun i => u i (some j)))
    constructor
    · intro h
      have same (i l : ι) : z i = z l := by
        apply e.injective
        funext m
        obtain ⟨a,b,v,hv⟩ := h m
        have word (s : ι) : e (z s) m = (a,b) := by
          have eq := congrArg (fun y => (y.1,y.2.1)) (hv s)
          have letter := hp (z s) ((p (z s)).symm m)
          rw [Equiv.apply_symm_apply] at letter
          change ((e (z s) m).1,w ((p (z s)).symm m)) = (a,b) at eq
          rwa [← letter,Prod.mk.eta] at eq
        rw [word i,word l]
      rintro (_|j) i l hi hl
      · exact same i l
      · exact (rearrange (z i) (fun s => same s i) j).mp (h _) i l hi hl
    · intro h m
      obtain ⟨s⟩ := ‹Nonempty ι›
      have same (i : ι) : z i = z s := h none i s (mem_univ _) (mem_univ _)
      obtain ⟨j,rfl⟩ := (p (z s)).surjective m
      exact (rearrange (z s) same j).mpr (h (some j))
  have term (m : Fin n) : (supply S x k).entries (fun i => f i (u i) m) =
      if V m then 1 else 0 := by
    simp [supply,V,Valid]
  unfold power
  simp_rw [term]
  change (∏ m, if V m then (1:ℚ) else 0) = if Agree (menu S w) D u then 1 else 0
  by_cases h : ∀ m, V m
  · rw [if_pos (key.mp h)]
    exact prod_eq_one fun m _ => if_pos (h m)
  · rw [if_neg (mt key.mpr h)]
    obtain ⟨m,hm⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ m) (if_neg hm)

#print axioms extract
end ATG.Geo
