import GeoFourNetwork

/-! Decode the visible part of each wire assignment at its own site.
Wordwise products of the local factors realize the powered network using
one copy of the supply. Inconsistent readings have zero supply entry. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter
open scoped Classical

theorem network_le {I B : Type} [Fintype I] [Fintype B] {X : Based (Fin 4)}
    {S : I → Finset (Fin 4)} {x : I → ℕ} {Z : B → Type} [∀ b, Fintype (Z b)]
    {edge : Fin 2 → B → I} {h : ℕ} (hs : ∀ i, (S i).Nonempty)
    (net : Network X.entries S Z edge h)
    (codes : ∀ᶠ n in atTop, WireCode S x Z edge n) : X ≤ supply S x 1 := by
  obtain ⟨F,bounded,locality,exactX⟩ := net
  refine ⟨X.dyadic,(supply S x 1).dyadic,fun r _ c _ => ⟨h,?_⟩⟩
  filter_upwards [codes] with n code
  obtain ⟨e,visible,consistent,unit⟩ := code
  let A := Axis X.axis n
  let Y := Axis (supply S x 1).axis n
  let D := (Fin n → Fin 2) × Payload Z n
  let enc (i) (d : D) := e i d.1 d.2
  let encode (d : D) : Key Y := fun i => enc i d
  have inj : Function.Injective encode := by
    rintro ⟨w,z⟩ ⟨w',z'⟩ eq
    have all i := (visible i w z w' z').mp (congrFun eq i)
    refine Prod.ext (all 0).1 ?_
    funext j b
    obtain ⟨i,hi⟩ := hs (edge (w j) b)
    exact (all i).2 j b hi
  let value (i) (u : A i) (d : D) := ∏ j, F i (d.1 j) (u j) (d.2 j)
  let f : Maps A Y Unit := fun i _ u y =>
    if ok : y ∈ Set.range (enc i) then value i u ok.choose else 0
  have eval (i) (u : A i) (d : D) : f i () u (encode d i) = value i u d := by
    have ok : encode d i ∈ Set.range (enc i) := ⟨d,rfl⟩
    have same := (visible i ok.choose.1 ok.choose.2 d.1 d.2).mp ok.choose_spec
    rw [show f i () u (encode d i) = value i u ok.choose from dif_pos ok]
    refine prod_congr rfl fun j _ => ?_
    rw [same.1]
    exact locality i _ _ _ _ (by rw [← same.1]; exact same.2 j)
  refine ⟨Unit,inferInstance,f,by simp; exact Nat.one_le_two_pow,?_,?_⟩
  · intro i a u y
    unfold f
    split
    · rename_i ok
      simpa only [Fintype.card_fin,mul_comm n h] using
        Height.prod (fun j : Fin n => bounded i (ok.choose.1 j) (u j) (ok.choose.2 j))
    · exact Height.zero _
  · intro u
    have eq : power X.entries n u = run f (power (supply S x 1).entries n) u := by
      rw [run,Fintype.sum_unique]
      calc
        _ = ∑ d : D, ∏ i, value i (u i) d := by
          simp only [power,exactX,Fintype.prod_sum]
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
          exact prod_comm
        _ = _ := by
          apply Fintype.sum_of_injective encode inj
          · intro y outside
            by_cases zero : power (supply S x 1).entries n y = 0
            · rw [zero,mul_zero]
            have off : ∃ i, y i ∉ Set.range (enc i) := by
              by_contra! all
              have every : ∀ i, ∃ d : D, enc i d = y i := all
              choose d hd using every
              have encoded : (fun i => e i (d i).1 (d i).2) = y := funext hd
              obtain ⟨w,z,same⟩ := consistent (fun i => (d i).1) (fun i => (d i).2)
                (by rwa [encoded])
              exact outside ⟨(w,z),(funext same).symm.trans encoded⟩
            obtain ⟨i,hi⟩ := off
            rw [prod_eq_zero (mem_univ i) (show f i default (u i) (y i) = 0 from dif_neg hi),
              zero_mul]
          · intro d
            have one : power (supply S x 1).entries n (encode d) = 1 := unit d.1 d.2
            rw [one,mul_one]
            exact prod_congr rfl fun i _ => (eval i (u i) d).symm
    exact ⟨0,0,High.zero _,Low.zero _,by simpa using eq⟩

#print axioms network_le
end ATG.Geo
