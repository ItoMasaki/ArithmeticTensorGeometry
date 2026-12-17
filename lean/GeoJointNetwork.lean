import GeoFourCounterexample

/-! Route each target label through a supply branch visible to all
its readers. The six-pair example uses every branch with positive
bit counts on all four sides and both diagonals. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

/-- One wire per target label. Several wires may use the same branch.
The total bit budget leaves room for rounding the schedule. -/
theorem route_labels {A I : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype I]
    {T : A → Finset (Fin 4)} {t : A → ℕ} {S : I → Finset (Fin 4)} {x : I → ℕ}
    {d : ℕ} (route : A → I) (ht : ∀ b, (T b).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (readers : ∀ b, T b ⊆ S (route b)) (cap : ∀ b, x (route b) = d)
    (room : (∑ b, t b) < d) : target T t ≤ supply S x 1 := by
  let Z := fun b => Fin (2 ^ t b)
  let f (i : Fin 4) (a : Fin 2) (u : (target T t).axis i) (z : ∀ b, Z b) : ℚ :=
    if a = 0 ∧ ∀ b (h : i ∈ T b), u b h = z b then 1 else 0
  refine network_of_room (Z := Z) (edge := fun _ => route) (bits := t) (h := 0)
    hs ⟨f,?_,?_,?_⟩ (fun b => (Fintype.card_fin _).le) (fun _ => cap) room
  · intro i a u z
    unfold f
    split <;> [exact Height.one _; exact Height.zero _]
  · intro i a u z z' same
    unfold f
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    exact forall_congr' fun b => forall_congr' fun h => by rw [same b (readers b h)]
  intro u
  choose site mem using ht
  let w : ∀ b, Z b := fun b => u (site b) b (mem b)
  have off (z : ∀ b, Z b) : (∏ i, f i 1 (u i) z) = 0 :=
    prod_eq_zero (mem_univ 0) (if_neg fun h => one_ne_zero h.1)
  rw [Fin.sum_univ_two]
  simp only [off,sum_const_zero,add_zero]
  rw [sum_eq_single w]
  · change (if Agree T (fun b => 2 ^ t b) u then (1:ℚ) else 0) = _
    split
    · rename_i agree
      exact (prod_eq_one fun i _ => if_pos ⟨rfl,fun b h => agree b i (site b) h (mem b)⟩).symm
    · rename_i bad
      have fails : ¬ ∀ i b (h : i ∈ T b), u i b h = w b :=
        fun ok => bad fun b i j hi hj => (ok i b hi).trans (ok j b hj).symm
      obtain ⟨i,hi⟩ := not_forall.mp fails
      exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi h.2)).symm
  · intro z _ ne
    obtain ⟨b,hb⟩ := not_forall.mp (mt funext ne)
    exact prod_eq_zero (mem_univ (site b)) (if_neg fun h => hb (h.2 b (mem b)).symm)
  · simp

namespace JointExample

def S : Fin 6 → Finset (Fin 4) := ![{0,2},{1,3},{0,1},{2,3},{0,3},{1,2}]
def t : Fin 6 → ℕ := ![8,8,1,1,1,1]
def x : Fin 6 → ℕ := fun _ => 21

theorem active : ∀ i, (S i).card = 2 ∧ 0 < t i ∧ 0 < x i := by decide

theorem comparison : target S t ≤ supply S x 1 := by
  refine route_labels (d := 21) id (by decide) (by decide) (fun _ => Subset.rfl) (fun _ => rfl) ?_
  simp [Fin.sum_univ_succ,t,Matrix.cons_val]

#print axioms route_labels
#print axioms active
#print axioms comparison
end JointExample
end ATG.Geo
