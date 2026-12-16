import GeoFourCounterexample

/-! Two seven-bit diagonal labels fit into the first two branches of
the supply menu. Its two side branches remain available for pricing. -/
noncomputable section
namespace ATG.Geo.DualExample
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

def T : Fin 2 → Finset (Fin 4) := ![{0,2},{1,3}]
def t : Fin 2 → ℕ := fun _ => 7
def S : Fin 4 → Finset (Fin 4) := ![{0,2},{1,3},{0,1},{0,3}]
def x : Fin 4 → ℕ := ![21,21,7,7]

private def edge (_ : Fin 2) : Fin 2 → Fin 4 := ![0,1]
private abbrev Z (_ : Fin 2) := Fin (2^7)
private abbrev W := (b : Fin 2) → Z b

private def localMap (i : Fin 4) (a : Fin 2) (u : (target T t).axis i) (z : W) : ℚ :=
  if a = 0 ∧ ∀ b (h : i ∈ T b), u b h = z b then 1 else 0

private theorem contraction [Fintype W] (u : Key (target T t).axis) :
    (target T t).entries u = ∑ a, ∑ z : W, ∏ i, localMap i a (u i) z := by
  choose site mem using (show ∀ b, (T b).Nonempty by decide)
  let w : W := fun b => u (site b) b (mem b)
  let ok := Agree T (fun b => 2^t b) u
  have active (z : W) : (∏ i, localMap i 0 (u i) z) =
      if z = w ∧ ok then (1 : ℚ) else 0 := by
    have valid : (∀ i b (h : i ∈ T b), u i b h = z b) ↔ z = w ∧ ok := by
      constructor
      · intro same
        exact ⟨funext fun b => (same (site b) b (mem b)).symm,
          fun b i j hi hj => (same i b hi).trans (same j b hj).symm⟩
      rintro ⟨rfl,agree⟩ i b h
      exact agree b i (site b) h (mem b)
    split
    · rename_i h
      exact prod_eq_one fun i _ => if_pos ⟨rfl,valid.mpr h i⟩
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp (mt valid.mp h)
      exact prod_eq_zero (mem_univ i) (if_neg fun test => hi test.2)
  have off (z : W) : (∏ i, localMap i 1 (u i) z) = 0 :=
    prod_eq_zero (mem_univ 0) (if_neg fun test => one_ne_zero test.1)
  change (if ok then (1 : ℚ) else 0) = _
  rw [Fin.sum_univ_two]
  by_cases h : ok <;> simp [active,off,h]

/-- The active selector copies each diagonal label to its two endpoints. -/
theorem comparison : target T t ≤ supply S x 1 := by
  refine network_of_room (Z := Z) (edge := edge) (bits := t) (d := 21) (h := 0)
    (by decide) ⟨localMap,?_,?_,?_⟩ ?_ (by decide) ?_
  · intro i a u z
    unfold localMap
    split <;> [exact Height.one _; exact Height.zero _]
  · intro i a u z z' same
    have matchEdge : ∀ a b, T b = S (edge a b) := by decide
    unfold localMap
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    exact forall_congr' fun b => forall_congr' fun h => by rw [same b (matchEdge a b ▸ h)]
  · intro u
    exact @contraction (@Pi.instFintype _ Z (fun a b => Classical.propDecidable (a = b))
      inferInstance inferInstance) u
  · intro b
    exact (Fintype.card_fin _).le
  · rw [Fin.sum_univ_two]
    decide

#print axioms comparison
end ATG.Geo.DualExample
