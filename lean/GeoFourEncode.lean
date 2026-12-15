import GeoFourNetwork

/-! Each local codeword carries the full selector and just those symbols
whose scheduled branch is visible at that site. A nonzero supply entry
forces agreement on each visible batch, even when a batch uses many slots. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

theorem encode {I B : Type} [Fintype I] {Z : B → Type} {S : I → Finset (Fin 4)}
    {x : I → ℕ} {edge : Fin 2 → B → I} {n : ℕ} (hs : ∀ i, (S i).Nonempty)
    (slots : ∀ w : Fin n → Fin 2, Slots x Z edge w) : WireCode S x Z edge n := by
  unfold Slots at slots
  choose p g enc branch recover using slots
  let batch (w : Fin n → Fin 2) (z : Payload Z n) (a : Fin 2 × B) : Batch Z w a :=
    fun j => z j.val a.2
  let symbol (w : Fin n → Fin 2) (z : Payload Z n) (j : Fin n) :=
    enc w j (batch w z (g w j))
  let e (i : Fin 4) (w : Fin n → Fin 2) (z : Payload Z n) (j : Fin n) :
      SupplyAxis S x 1 i := (w j,⟨p w j,fun _ => symbol w z j⟩)
  have decode (w : Fin n → Fin 2) (z z' : Payload Z n) (i i' : Fin 4)
      (equal : ∀ j, i ∈ S (p w j) → i' ∈ S (p w j) → symbol w z j = symbol w z' j)
      (j : Fin n) (b : B) (hi : i ∈ S (edge (w j) b)) (hi' : i' ∈ S (edge (w j) b)) :
      z j b = z' j b := by
    have agree (a : Fin 2 × B) (ha : i ∈ S (edge a.1 a.2)) (ha' : i' ∈ S (edge a.1 a.2)) :
        batch w z a = batch w z' a := by
      apply recover w a
      intro t ht
      subst a
      exact equal t (by rwa [branch]) (by rwa [branch])
    exact congrFun (agree (w j,b) hi hi') ⟨j,rfl⟩
  have local_eq (i : Fin 4) (w : Fin n → Fin 2) (z : Payload Z n)
      (w' : Fin n → Fin 2) (z' : Payload Z n) :
      e i w z = e i w' z' ↔ w = w' ∧ ∀ j b, i ∈ S (edge (w j) b) → z j b = z' j b := by
    constructor
    · intro h
      have eq : w = w' := funext fun j => congrArg Prod.fst (congrFun h j)
      subst w'
      refine ⟨rfl,fun j b hj => decode w z z' i i ?_ j b hj hj⟩
      intro t ht _
      exact congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (congrFun h t))).2) ht
    · rintro ⟨rfl,h⟩
      funext j
      unfold e
      congr 2
      funext hi
      refine congrArg (enc w j) ?_
      funext t
      apply h t.val (g w j).2
      rw [t.property,← branch]
      exact hi
  refine ⟨e,local_eq,?_,?_⟩
  · intro w z nonzero
    have live (j : Fin n) : ∃ (a : Fin 2) (q : I) (v : Fin (2^x q)),
        ∀ i, e i (w i) (z i) j = (a,⟨q,fun _ => v⟩) := by
      refine Classical.byContradiction fun no => ?_
      apply nonzero
      apply prod_eq_zero (mem_univ j)
      exact if_neg no
    choose a q v hv using live
    have shared (i : Fin 4) : w i = a := funext fun j => congrArg Prod.fst (hv j i)
    have equal (i i' : Fin 4) (j : Fin n) (hi : i ∈ S (p a j)) (hi' : i' ∈ S (p a j)) :
        symbol a (z i) j = symbol a (z i') j := by
      obtain ⟨r,y,hr⟩ := show ∃ (r : I) (y : Fin (2^x r)),
          ∀ s, e s a (z s) j = (a j,⟨r,fun _ => y⟩) from
        ⟨q j,v j,fun s => by rw [← hv j s,shared s]⟩
      have tag : p a j = r := congrArg (fun t => t.2.1) (hr i)
      subst r
      have at_reader (s : Fin 4) (h : s ∈ S (p a j)) : symbol a (z s) j = y :=
        congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (hr s))).2) h
      exact (at_reader i hi).trans (at_reader i' hi').symm
    choose reader reads using hs
    let common : Payload Z n := fun j b => z (reader (edge (a j) b)) j b
    refine ⟨a,common,fun i => ?_⟩
    rw [shared]
    exact (local_eq i a (z i) a common).mpr ⟨rfl,fun j b hi =>
      decode a (z i) (z (reader (edge (a j) b))) i _ (equal i _) j b hi (reads _)⟩
  · intro w z
    apply prod_eq_one
    exact fun j _ => if_pos ⟨w j,p w j,symbol w z j,fun _ => rfl⟩

#print axioms encode
end ATG.Geo
