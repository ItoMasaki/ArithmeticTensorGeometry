import GeoFourClifford
import GeoFourNetwork

/-! A network on the four sides of a square that transmits two diagonal
labels. The selector chooses which endpoint of the short diagonal reads
the first signed permutation. The other short label is copied to site 3. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

/-- Four sides followed by the two diagonals. -/
def S : Fin 6 → Finset (Fin 4) := ![{0,1},{0,3},{1,2},{2,3},{0,2},{1,3}]

def x (p : Fin 6) : ℕ := if p < 4 then 1034 else 0

def t (p : Fin 6) : ℕ := if p = 4 then 9 else if p = 5 then 512 else 0

set_option exponentiation.threshold 1100

private abbrev AxisAt := (target S t).axis

private def decode : Fin (2^512) ≃ State 512 :=
  Fintype.equivOfCardEq (by simp [State,Fintype.card_fun])

private def short {i : Fin 4} (u : AxisAt i) : Fin 512 :=
  if h : i ∈ S 4 then u 4 h else 0

private def long {i : Fin 4} (u : AxisAt i) : State 512 :=
  if h : i ∈ S 5 then decode (u 5 h) else fun _ => false

private theorem target_entry (u : Key AxisAt) :
    (target S t).entries u =
      if short (u 0) = short (u 2) ∧ long (u 1) = long (u 3) then 1 else 0 := by
  let d := fun p => 2 ^ t p
  have e : Agree S d u ↔
      short (u 0) = short (u 2) ∧ long (u 1) = long (u 3) := by
    simp only [short,long,dif_pos (show (0 : Fin 4) ∈ S 4 by decide),
      dif_pos (show (2 : Fin 4) ∈ S 4 by decide),dif_pos (show (1 : Fin 4) ∈ S 5 by decide),
      dif_pos (show (3 : Fin 4) ∈ S 5 by decide),Equiv.apply_eq_iff_eq]
    constructor
    · intro h
      exact ⟨h 4 0 2 _ _,h 5 1 3 _ _⟩
    rintro ⟨h,k⟩ p i j hi hj
    by_cases four : p = 4
    · subst p
      have pair : S 4 = {0,2} := rfl
      have which (r) : r ∈ S 4 → r = 0 ∨ r = 2 := by simp [pair]
      rcases which i hi with rfl | rfl <;> rcases which j hj with rfl | rfl
      · rfl
      · exact h
      · exact h.symm
      · rfl
    by_cases five : p = 5
    · subst p
      have pair : S 5 = {1,3} := rfl
      have which (r) : r ∈ S 5 → r = 1 ∨ r = 3 := by simp [pair]
      rcases which i hi with rfl | rfl <;> rcases which j hj with rfl | rfl
      · rfl
      · exact k
      · exact k.symm
      · rfl
    have one : d p = 1 := by simp [d,t,four,five]
    haveI : Subsingleton (Fin (d p)) := by rw [one]; infer_instance
    exact Subsingleton.elim _ _
  change (if Agree S d u then (1:ℚ) else 0) = _
  exact if_congr e rfl rfl

private def Z : Fin 3 → Type := ![State 512, State 512, Fin 512]

private instance finiteZ : ∀ b, Fintype (Z b) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · exact inferInstanceAs (Fintype (State 512))
  · exact inferInstanceAs (Fintype (State 512))
  · exact inferInstanceAs (Fintype (Fin 512))

private def edge : Fin 2 → Fin 3 → Fin 6 := ![![0,1,3],![2,3,1]]

private abbrev W := (b : Fin 3) → Z b

private def wires : W ≃ State 512 × State 512 × Fin 512 :=
  (Fin.consEquiv Z).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (piFinTwoEquiv (fun i : Fin 2 => Z i.succ)))

private def localMap (i : Fin 4) (a : Fin 2) (u : AxisAt i) (z : W) : ℚ :=
  if i = 1 then (if z 0 = long u then 1 else 0)
  else if i = 3 then gamma (z 2) (z 1) (long u) / 2
  else if (i = 0 ↔ a = 0) then gamma (short u) (z 0) (z 1)
  else if z 2 = short u then 1 else 0

private theorem bounded (i : Fin 4) (a : Fin 2) (u : AxisAt i) (z : W) :
    Height 1 (localMap i a u z) := by
  have half : Height 1 (1/2) := ⟨by rw [abs_of_pos (by norm_num : (0:ℚ) < 1/2)]; norm_num,1,by norm_num⟩
  unfold localMap
  split
  · split <;> [exact Height.one _; exact Height.zero _]
  split
  · rw [div_eq_mul_one_div]
    exact (gamma_height _ _ _).mul half
  split
  · exact (gamma_height _ _ _).mono (by decide)
  · split <;> [exact Height.one _; exact Height.zero _]

private theorem locality (i : Fin 4) (a : Fin 2) (u : AxisAt i) (z z' : W)
    (same : ∀ b, i ∈ S (edge a b) → z b = z' b) :
    localMap i a u z = localMap i a u z' := by
  fin_cases i <;> fin_cases a <;> simp +decide only [localMap,if_true,if_false] <;>
    first
    | rw [same 0 (by decide),same 1 (by decide)]
    | rw [same 0 (by decide)]
    | rw [same 2 (by decide),same 1 (by decide)]
    | rw [same 2 (by decide)]

private theorem branch [Fintype W] (u : Key AxisAt) (a : Fin 2) :
    (∑ z : W, ∏ i, localMap i a (u i) z) =
    let i := if a = 0 then short (u 0) else short (u 2)
    let j := if a = 0 then short (u 2) else short (u 0)
    (∑ v, gamma i (long (u 1)) v * gamma j v (long (u 3))) / 2 := by
  let i := if a = 0 then short (u 0) else short (u 2)
  let j := if a = 0 then short (u 2) else short (u 0)
  let term (p : State 512 × State 512 × Fin 512) :=
    if p.1 = long (u 1) then
      if p.2.2 = j then gamma i p.1 p.2.1 * gamma p.2.2 p.2.1 (long (u 3)) / 2
      else 0
    else 0
  have split (z : W) : (∏ r, localMap r a (u r) z) = term (wires z) := by
    rw [Fin.prod_univ_four]
    change _ = term (z 0,z 1,z 2)
    fin_cases a <;> simp +decide only [term,i,j,localMap,if_true,if_false] <;>
      split_ifs <;> ring
  rw [Fintype.sum_equiv wires _ term split,Fintype.sum_prod_type]
  rw [sum_eq_single (long (u 1))]
  · simp [term,Fintype.sum_prod_type,div_eq_mul_inv,sum_mul,i,j]
  · intro r _ ne
    simp [term,ne]
  · simp

private theorem sum_network [Fintype W] (u : Key AxisAt) :
    (target S t).entries u = ∑ a, ∑ z : W, ∏ i, localMap i a (u i) z := by
  rw [target_entry,Fin.sum_univ_two,branch,branch]
  simp +decide only [if_true,if_false,← add_div,crossing]
  split <;> norm_num

/-- Each choice uses 512 bits for the long input, 512 for the
intermediate state and 9 for a generator index, all on side edges. -/
theorem square_network :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (Z : B → Type) (_ : ∀ b, Fintype (Z b))
      (bits : B → ℕ) (edge : Fin 2 → B → Fin 6) (h : ℕ),
      Network (target S t).entries S Z edge h ∧ (∀ b, Fintype.card (Z b) ≤ 2^bits b) ∧
        (∀ a b, x (edge a b) = 1034) ∧ (∑ b, bits b) < 1034 := by
  refine ⟨Fin 3,inferInstance,inferInstance,Z,finiteZ,![512,512,9],edge,1,
    ⟨localMap,bounded,locality,?_⟩,?_,by decide,?_⟩
  · intro u
    exact @sum_network (@Pi.instFintype _ Z (fun a b => Classical.propDecidable (a = b))
      inferInstance finiteZ) u
  · intro b
    fin_cases b
    · change Fintype.card (State 512) ≤ 2 ^ 512
      simp [State,Fintype.card_fun]
    · change Fintype.card (State 512) ≤ 2 ^ 512
      simp [State,Fintype.card_fun]
    · change Fintype.card (Fin 512) ≤ 2 ^ 9
      rw [Fintype.card_fin]
      decide
  · rw [Fin.sum_univ_three]
    decide

#print axioms square_network
end ATG.Geo.Clifford
