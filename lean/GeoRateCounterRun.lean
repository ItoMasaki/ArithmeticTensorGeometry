import PrecisionRebatch
import GeoRateCounterEncode
import GeoFourCounterexample

/-! Parallel repetition of a binary network comparison. The target
alphabets split into r letters, the selector has r bits, and the
height bound is multiplied by r. The copy count stays one. -/
namespace ATG.Geo.RepeatNetwork
open ATG.ModOrder ATG.Precision Finset Filter
open scoped Classical

theorem scaled_le {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {S : I → Finset (Fin 4)} {t x : I → ℕ} {Z : B → Type} [∀ b, Fintype (Z b)]
    {edge : Fin 2 → B → I} {h r : ℕ} (hs : ∀ i, (S i).Nonempty)
    (net : Network (target S t).entries S Z edge h)
    (codes : ∀ᶠ n in atTop, WireCode S x Z edge n r) :
    target S (fun i => t i * r) ≤ supply S (fun i => x i * r) r := by
  let X := target S (fun i => t i * r)
  let V := supply S (fun i => x i * r) r
  obtain ⟨unpack,split⟩ := target_unbatch S t r
  obtain ⟨F,bounded,locality,exactX⟩ := net
  refine ⟨X.dyadic,V.dyadic,fun _ _ _ _ => ⟨h * r,?_⟩⟩
  filter_upwards [codes] with n code
  obtain ⟨e,visible,consistent,unit⟩ := code
  let A := Axis X.axis n
  let Y := Axis V.axis n
  let D := Word n r × DataWord Z n r
  let enc (i) (d : D) := e i d.1 d.2
  let encode (d : D) : Key Y := fun i => enc i d
  have inj : Function.Injective encode := by
    rintro ⟨w,z⟩ ⟨w',z'⟩ eq
    have all i := (visible i w z w' z').mp (congrFun eq i)
    refine Prod.ext (all 0).1 ?_
    funext j b
    obtain ⟨i,hi⟩ := hs (edge (w j) b)
    exact (all i).2 j b hi
  let value (i) (u : A i) (d : D) := ∏ j, F i (d.1 j) (unpack i (u j.1) j.2) (d.2 j)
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
      simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm,mul_assoc,mul_left_comm] using
        Height.prod (fun j : Fin n × Fin r =>
          bounded i (ok.choose.1 j) (unpack i (u j.1) j.2) (ok.choose.2 j))
    · exact Height.zero _
  · intro u
    have eq : power X.entries n u = run f (power V.entries n) u := by
      rw [run,Fintype.sum_unique]
      calc
        _ = ∑ d : D, ∏ i, value i (u i) d := by
          unfold power X
          simp only [split]
          rw [← Fintype.prod_prod_type' (fun j k =>
            (target S t).entries (fun i => unpack i (u i j) k))]
          simp only [exactX,Fintype.prod_sum]
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
          exact prod_comm
        _ = _ := by
          apply Fintype.sum_of_injective encode inj
          · intro y outside
            by_cases zero : power V.entries n y = 0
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
            apply mul_eq_zero_of_left
            apply prod_eq_zero (mem_univ i)
            unfold f
            rw [dif_neg hi]
          · intro d
            have one : power V.entries n (encode d) = 1 := unit d.1 d.2
            rw [one,mul_one]
            exact prod_congr rfl fun i _ => (eval i (u i) d).symm
    exact ⟨0,0,High.zero _,Low.zero _,by simpa using eq⟩

#print axioms scaled_le
end ATG.Geo.RepeatNetwork

namespace ATG.Geo.Clifford
open ATG.Precision

theorem square_scaled_comparison (r : ℕ) (hr : 0 < r) :
    target S (fun i => t i * r) ≤ supply S (fun i => x i * r) r := by
  obtain ⟨B,_,_,Z,_,bits,edge,h,net,size,cap,room⟩ := square_network
  exact RepeatNetwork.scaled_le square_nonempty net
    ((RepeatNetwork.schedule hr size cap room).mono fun _ slots =>
      RepeatNetwork.encode square_nonempty slots)

#print axioms square_scaled_comparison
end ATG.Geo.Clifford
