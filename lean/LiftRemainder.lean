import ModTail
import ModProduct

/-! From block multiples to every large power when only the supply has
a unit coordinate. Use the preceding multiple and append an exact dense
restriction for the bounded remainder. -/
noncomputable section
namespace ATG.ModOrder
open Filter Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {X : Tensor A} {Y : Tensor B}
    {n l r h c K : ℕ}

private theorem full_coordinates [Nonempty ι] [∀ i, Fintype (A i)]
    (hx : ∀ x, Height h (X x)) (unit : ∃ y, Y y = 1) :
    ∃ f : Maps A B (Key A), Bounded h f ∧ run f Y = X := by
  classical
  obtain ⟨y₀,hy₀⟩ := unit
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let f : Maps A B (Key A) := fun i j x y =>
    if x = j i ∧ y = y₀ i then (if i = i₀ then X j else 1) else 0
  refine ⟨f,?_,?_⟩
  · intro i j x y
    unfold f
    split
    · split
      · exact hx _
      · exact Height.one _
    · exact Height.zero _
  · funext x
    unfold run
    rw [sum_eq_single x]
    · rw [sum_eq_single y₀]
      · simp [f,hy₀]
      · intro y _ ne
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
        rw [prod_eq_zero (mem_univ i) (show f i x (x i) (y i) = 0 by simp [f,hi]),zero_mul]
      · simp
    · intro j _ ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
      apply sum_eq_zero
      intro y _
      rw [prod_eq_zero (mem_univ i) (show f i j (x i) (y i) = 0 by simp [f,hi]),zero_mul]
    · simp

private def extendMaps {J L : Type} (f : Maps (Axis A n) (Axis B n) J)
    (g : Maps (Axis A l) (Axis B l) L) : Maps (Axis A (n+l)) (Axis B (n+l)) (J × L) :=
  fun i p x y =>
    f i p.1 (fun a => x (Fin.castAdd l a)) (fun a => y (Fin.castAdd l a)) *
    g i p.2 (fun a => x (Fin.natAdd n a)) (fun a => y (Fin.natAdd n a))

private theorem run_extend {J L : Type} [Fintype J] [Fintype L]
    (f : Maps (Axis A n) (Axis B n) J) (g : Maps (Axis A l) (Axis B l) L)
    (Y : Tensor B) (u : Key (Axis A n)) (v : Key (Axis A l)) :
    run (extendMaps f g) (power Y (n+l)) (appendKeys A n l (u,v)) =
      run f (power Y n) u * run g (power Y l) v := by
  unfold run
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (appendKeys B n l)
  rintro ⟨s,w⟩
  rw [power_append]
  simp [extendMaps, appendKeys, prod_mul_distrib]
  rw [mul_mul_mul_comm]

variable [Nonempty ι] [∀ i, Fintype (A i)]

/-- Append l exact factors. Both the divisibility and absolute errors
pay the same h*l bits from the appended coefficient. -/
theorem Test.append_remainder (p : Test X Y (2*r) (h+c+c) K n)
    (hx : ∀ x, Height h (X x)) (unit : ∃ y, Y y = 1)
    (hl : l ≤ n) (room : (∑ i, Fintype.card (A i))*l*(2*r) ≤ n+l) :
    Test X Y r c (K+h) (n+l) := by
  obtain ⟨J,_,f,count,bound,acc⟩ := p
  obtain ⟨y₀,hy₀⟩ := unit
  have one : ∃ y, power Y l y = 1 :=
    ⟨fun i _ => y₀ i, prod_eq_one fun _ _ => hy₀⟩
  obtain ⟨g,hg,eq⟩ := full_coordinates (height_power hx l) one
  refine ⟨J × Key (Axis A l),inferInstance,extendMaps f g,?_,?_,?_⟩
  · rw [Fintype.card_prod]
    apply combine_counts (count.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n l)))
    refine (Nat.pow_le_pow_left (key_size A l) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) room
  · intro i j x y
    unfold extendMaps
    refine ((bound _ _ _ _).mul (hg _ _ _ _)).mono ?_
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left K (Nat.le_add_right n l))
      (Nat.mul_le_mul_left h (Nat.le_add_left l n))
  · have budget : h*l + c*(n+l) ≤ (h+c+c)*n := by
      rw [add_mul,add_mul,mul_add]
      have := Nat.mul_le_mul_left c hl
      have := Nat.mul_le_mul_left h hl
      omega
    intro z
    obtain ⟨⟨u,v⟩,rfl⟩ := (appendKeys A n l).surjective z
    rw [power_append,run_extend,eq]
    exact ((acc.mono budget) u).mul_fixed (height_power hx l v)

/-- A unit in the supply suffices even when all the nonzero target
coefficients have odd factors or nontrivial denominators. -/
theorem Batches.rel_of_supply_unit (bs : Batches X Y)
    (dx : Dyadic X) (dy : Dyadic Y) (unit : ∃ y, Y y = 1) : Rel X Y := by
  refine ⟨dx,dy,?_⟩
  obtain ⟨h,hx⟩ := dx
  intro r hr c hc
  obtain ⟨p,K,hp,tests⟩ := bs (2*r) (by positivity) (h+c+c) (by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 tests
  let d := ∑ i, Fintype.card (A i)
  refine ⟨K+h,?_⟩
  filter_upwards [eventually_ge_atTop (m*p), eventually_ge_atTop p,
    eventually_ge_atTop (d*p*(2*r))] with t h₁ h₂ h₃
  have rem := (Nat.mod_lt t hp).le
  have pos : 1 ≤ t / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h₂)
  have size : t%p ≤ p*(t/p) := rem.trans (Nat.le_mul_of_pos_right p pos)
  have room : d*(t%p)*(2*r) ≤ p*(t/p)+t%p := by
    rw [Nat.div_add_mod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d rem)).trans h₃
  have test := hm (t/p) ((Nat.le_div_iff_mul_le hp).mpr h₁)
  simpa only [Nat.div_add_mod] using test.append_remainder hx unit size room

#print axioms Test.append_remainder
#print axioms Batches.rel_of_supply_unit
end ATG.ModOrder
