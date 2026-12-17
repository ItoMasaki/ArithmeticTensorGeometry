import LiftSelector

/-! A complete supply word consists of a visible selector and branch
sequence, with one array of symbols per branch. Reading that word at a
site hides exactly the arrays whose supports do not contain the site. -/
noncomputable section
namespace ATG.Precision.Batching
open ATG.ModOrder ATG.Lift Finset
open scoped Classical

variable {ι I : Type} {k n l m : ℕ} {x y : I → ℕ}

abbrev Tag (I : Type) (k n : ℕ) := Fin n → Fin (2^k) × I

abbrev Fiber (a : Tag I k n) (p : I) := {j // (a j).2 = p}

abbrev ArrayAt (x : I → ℕ) (a : Tag I k n) (p : I) :=
  Fiber a p → Fin (2^x p)

abbrev Payload (x : I → ℕ) (a : Tag I k n) := (p : I) → ArrayAt x a p

variable (S : I → Finset ι)

def read (i : ι) (a : Tag I k n) (v : Payload x a) : Axis (SupplyAxis S x k) n i :=
  fun j => ((a j).1,⟨(a j).2,fun _ => v (a j).2 ⟨j,rfl⟩⟩)

theorem tag_eq {i : ι} {a b : Tag I k n} {v : Payload x a} {u : Payload x b}
    (h : read S i a v = read S i b u) : a = b :=
  funext fun j => congrArg (fun z => (z.1,z.2.1)) (congrFun h j)

theorem read_eq (i : ι) (a : Tag I k n) (v u : Payload x a) :
    read S i a v = read S i a u ↔ ∀ p, i ∈ S p → v p = u p := by
  constructor
  · intro h p hi
    funext j
    obtain ⟨j,rfl⟩ := j
    exact congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (congrFun h j))).2) hi
  intro h
  funext j
  unfold read
  congr 2
  funext hi
  rw [h _ hi]

private def group (a : Tag I k n) (v : (j : Fin n) → Fin (2^x (a j).2)) :
    Payload x a := fun _ j => j.property ▸ v j.val

private theorem read_group (i : ι) (a : Tag I k n)
    (v : (j : Fin n) → Fin (2^x (a j).2)) (j : Fin n) :
    read S i a (group (x := x) a v) j = ((a j).1,⟨(a j).2,fun _ => v j⟩) := rfl

theorem represent (i : ι) (z : Axis (SupplyAxis S x k) n i) :
    ∃ a : Tag I k n, ∃ v : Payload x a, z = read S i a v := by
  have rep (j : Fin n) : ∃ (a : Fin (2^k)) (p : I) (v : Fin (2^x p)),
      z j = (a,⟨p,fun _ => v⟩) := by
    obtain ⟨a,p,f⟩ := z j
    by_cases hi : i ∈ S p
    · exact ⟨a,p,f hi,rfl⟩
    · refine ⟨a,p,⟨0,by positivity⟩,?_⟩
      congr 2
      funext h
      exact (hi h).elim
  choose a p v hv using rep
  refine ⟨fun j => (a j,p j),group (x := x) (fun j => (a j,p j)) v,?_⟩
  funext j
  rw [read_group]
  exact hv j

def Live (z : Key (Axis (SupplyAxis S x k) n)) : Prop :=
  ∃ a : Tag I k n, ∃ v : Payload x a, ∀ i, z i = read S i a v

theorem value [Fintype I] [DecidableEq ι] (z : Key (Axis (SupplyAxis S x k) n)) :
    power (supply S x k).entries n z = if Live S z then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨a,v,hv⟩ := h
    apply prod_eq_one
    intro j _
    exact if_pos ⟨(a j).1,(a j).2,v (a j).2 ⟨j,rfl⟩,fun i => congrFun (hv i) j⟩
  · rename_i h
    by_contra nz
    apply h
    have uniform (j : Fin n) : UniformWord S x k (fun i => z i j) := by
      have pos := prod_ne_zero_iff.mp nz j (mem_univ _)
      rw [supply_entry] at pos
      exact of_not_not (fun no => pos (if_neg no))
    choose a p v hv using uniform
    refine ⟨fun j => (a j,p j),group (x := x) (fun j => (a j,p j)) v,fun i => ?_⟩
    funext j
    rw [read_group]
    exact hv j i

/-- Tags can also be distinguished by the data on a full support.
Two local views agreeing with the same global output word must have
come from a single input tag. -/
theorem reindex_detect [Fintype I] [DecidableEq ι] [Nonempty ι]
    (f : Tag I k n → Tag I l m)
    (enc : ∀ a p, ArrayAt x a p ↪ ArrayAt y (f a) p)
    (detect : ∀ (i j : ι) (a a' : Tag I k n) (v : Payload x a) (v' : Payload x a')
        (b : Tag I l m) (w : Payload y b),
      read S i (f a) (fun p => enc a p (v p)) = read S i b w →
      read S j (f a') (fun p => enc a' p (v' p)) = read S j b w → a = a') :
    ∃ e : ∀ i, Axis (supply S x k).axis n i → Axis (supply S y l).axis m i,
      ∀ z, power (supply S x k).entries n z =
        power (supply S y l).entries m (fun i => e i (z i)) := by
  choose a v rep using represent (x := x) (k := k) (n := n) S
  let pack (b : Tag I k n) (w : Payload x b) : Payload y (f b) :=
    fun p => enc b p (w p)
  let e (i : ι) (z : Axis (SupplyAxis S x k) n i) : Axis (SupplyAxis S y l) m i :=
    read S i (f (a i z)) (pack (a i z) (v i z))
  have forward (i : ι) (z : Axis (SupplyAxis S x k) n i)
      (b : Tag I k n) (w : Payload x b) (h : z = read S i b w) :
      e i z = read S i (f b) (pack b w) := by
    have eq := (rep i z).symm.trans h
    obtain rfl := tag_eq S eq
    apply (read_eq S _ _ _ _).mpr
    intro p hi
    exact congrArg (enc _ p) ((read_eq S _ _ _ _).mp eq p hi)
  refine ⟨e,fun z => ?_⟩
  rw [value,value]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨b,w,h⟩
    exact ⟨f b,pack b w,fun i => forward i _ _ _ (h i)⟩
  rintro ⟨b,w,h⟩
  obtain ⟨o⟩ := ‹Nonempty ι›
  have common (i : ι) : f (a i (z i)) = b := tag_eq S (h i)
  obtain rfl := common o
  let t := a o (z o)
  haveI (p : I) : Nonempty (ArrayAt x t p) := ⟨fun _ => ⟨0,by positivity⟩⟩
  let u : Payload x t := fun p => Function.invFun (enc t p) (w p)
  refine ⟨t,u,fun i => ?_⟩
  have back (b' : Tag I k n) (w' : Payload x b')
      (eq : read S i (f b') (pack b' w') = read S i (f t) w) :
      read S i b' w' = read S i t u := by
    have tags : b' = t := detect i o b' t w' (v o (z o)) (f t) w eq (h o)
    subst b'
    apply (read_eq S _ _ _ _).mpr
    intro p hi
    have symbols := (read_eq S _ _ _ _).mp eq p hi
    unfold u
    rw [← symbols]
    exact (Function.leftInverse_invFun (enc t p).injective (w' p)).symm
  exact (rep i (z i)).trans (back _ _ (h i))

/-- Encode tags injectively, and, after fixing the tags, independently
embed the arrays of each branch. No agreement is imposed outside the
support of the corresponding branch. -/
theorem reindex [Fintype I] [DecidableEq ι] [Nonempty ι]
    (f : Tag I k n → Tag I l m) (inj : Function.Injective f)
    (enc : ∀ a p, ArrayAt x a p ↪ ArrayAt y (f a) p) :
    ∃ e : ∀ i, Axis (supply S x k).axis n i → Axis (supply S y l).axis m i,
      ∀ z, power (supply S x k).entries n z =
        power (supply S y l).entries m (fun i => e i (z i)) := by
  apply reindex_detect S f enc
  intro i j a a' v v' b w h h'
  exact inj ((tag_eq S h).trans (tag_eq S h').symm)

#print axioms tag_eq
#print axioms read_eq
#print axioms represent
#print axioms value
#print axioms reindex_detect
#print axioms reindex
end ATG.Precision.Batching
