import GeoRateCounterSchedule

/-! Store the full selector word in n symbols of r bits each. The
remaining symbols reveal exactly the scheduled payload at each site. -/
namespace ATG.Geo.RepeatNetwork
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {I B : Type} [Fintype I] {Z : B → Type} {S : I → Finset (Fin 4)}
    {x : I → ℕ} {edge : Fin 2 → B → I} {n r : ℕ}

def WireCode (S : I → Finset (Fin 4)) (x : I → ℕ) (Z : B → Type)
    (edge : Fin 2 → B → I) (n r : ℕ) : Prop :=
  ∃ e : (i : Fin 4) → Word n r → DataWord Z n r →
      Axis (supply S (fun p => x p * r) r).axis n i,
    (∀ i w z w' z', e i w z = e i w' z' ↔
      w = w' ∧ ∀ j b, i ∈ S (edge (w j) b) → z j b = z' j b) ∧
    (∀ (w : Fin 4 → Word n r) (z : Fin 4 → DataWord Z n r),
      power (supply S (fun p => x p * r) r).entries n (fun i => e i (w i) (z i)) ≠ 0 →
      ∃ a v, ∀ i, e i (w i) (z i) = e i a v) ∧
    ∀ w z, power (supply S (fun p => x p * r) r).entries n (fun i => e i w z) = 1

theorem encode (hs : ∀ i, (S i).Nonempty)
    (slots : ∀ w : Word n r, Slots x Z edge w) : WireCode S x Z edge n r := by
  unfold Slots at slots
  choose p g enc branch recover using slots
  let batch (w : Word n r) (z : DataWord Z n r) (a : Fin 2 × B) : Batch Z w a :=
    fun j => z j.val a.2
  let symbol (w : Word n r) (z : DataWord Z n r) (j : Fin n) :=
    enc w j (batch w z (g w j))
  let pack : Word n r ≃ (Fin n → Fin (2^r)) :=
    Fintype.equivOfCardEq (by simp [Word,Fintype.card_fun,← pow_mul,mul_comm n r])
  let e (i : Fin 4) (w : Word n r) (z : DataWord Z n r) (j : Fin n) :
      SupplyAxis S (fun q => x q * r) r i := (pack w j,⟨p w j,fun _ => symbol w z j⟩)
  have decode (w : Word n r) (z z' : DataWord Z n r) (i i' : Fin 4)
      (equal : ∀ j, i ∈ S (p w j) → i' ∈ S (p w j) → symbol w z j = symbol w z' j)
      (j : Fin n × Fin r) (b : B) (hi : i ∈ S (edge (w j) b)) (hi' : i' ∈ S (edge (w j) b)) :
      z j b = z' j b := by
    have agree (a : Fin 2 × B) (ha : i ∈ S (edge a.1 a.2)) (ha' : i' ∈ S (edge a.1 a.2)) :
        batch w z a = batch w z' a := by
      apply recover w a
      intro t ht
      subst a
      exact equal t (by rwa [branch]) (by rwa [branch])
    exact congrFun (agree (w j,b) hi hi') ⟨j,rfl⟩
  have local_eq (i : Fin 4) (w : Word n r) (z : DataWord Z n r)
      (w' : Word n r) (z' : DataWord Z n r) :
      e i w z = e i w' z' ↔ w = w' ∧ ∀ j b, i ∈ S (edge (w j) b) → z j b = z' j b := by
    constructor
    · intro h
      have eq : w = w' := pack.injective <| funext fun j => congrArg Prod.fst (congrFun h j)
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
    have live (j : Fin n) : ∃ (a : Fin (2^r)) (q : I) (v : Fin (2^(x q * r))),
        ∀ i, e i (w i) (z i) j = (a,⟨q,fun _ => v⟩) := by
      refine Classical.byContradiction fun no => ?_
      apply nonzero
      apply prod_eq_zero (mem_univ j)
      exact if_neg no
    choose a₀ q v hv using live
    let a := pack.symm a₀
    have re : pack a = a₀ := pack.apply_symm_apply a₀
    have shared (i : Fin 4) : w i = a := by
      apply pack.injective
      rw [re]
      exact funext fun j => congrArg Prod.fst (hv j i)
    have equal (i i' : Fin 4) (j : Fin n) (hi : i ∈ S (p a j)) (hi' : i' ∈ S (p a j)) :
        symbol a (z i) j = symbol a (z i') j := by
      obtain ⟨b,y,hb⟩ := show ∃ (q : I) (y : Fin (2^(x q * r))),
          ∀ s, e s a (z s) j = (a₀ j,⟨q,fun _ => y⟩) from
        ⟨q j,v j,fun s => by rw [← hv j s,shared s]⟩
      have tag : p a j = b := congrArg (fun t => t.2.1) (hb i)
      subst b
      have at_reader (s : Fin 4) (h : s ∈ S (p a j)) : symbol a (z s) j = y :=
        congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (hb s))).2) h
      exact (at_reader i hi).trans (at_reader i' hi').symm
    choose reader reads using hs
    let common : DataWord Z n r := fun j b => z (reader (edge (a j) b)) j b
    refine ⟨a,common,fun i => ?_⟩
    rw [shared]
    exact (local_eq i a (z i) a common).mpr ⟨rfl,fun j b hi =>
      decode a (z i) (z (reader (edge (a j) b))) i _ (equal i _) j b hi (reads _)⟩
  · intro w z
    apply prod_eq_one
    exact fun j _ => if_pos ⟨pack w j,p w j,symbol w z j,fun _ => rfl⟩

#print axioms encode
end ATG.Geo.RepeatNetwork
