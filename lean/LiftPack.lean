import LiftSelector

/-! A common selector at every site can absorb copies without increasing
the coefficient magnitudes. The selector word is read locally, and any
disagreement between sites is killed by the supply tensor itself. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {I ι K J L : Type} {A B : ι → Type} [NormedField K]
  {S : I → Finset ι} {x : I → ℕ} {n k m h l : ℕ}

section
variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [∀ i, Fintype (B i)]
    [Fintype J] [Fintype L]

private theorem pad_maps {Y : Tensor B} {f : Local K A B J}
    (bound : ∀ i j u v, ‖f i j u v‖ ≤ 2^h)
    (cap : Fintype.card J ≤ Fintype.card L) :
    ∃ g : Local K A B L, (∀ i j u v, ‖g i j u v‖ ≤ 2^h) ∧ runK g Y = runK f Y := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  let g : Local K A B L := fun i => Function.extend e (f i) 0
  have outside (i : ι) (j : L) (hj : j ∉ Set.range e) : g i j = 0 :=
    Function.extend_apply' _ _ j hj
  have inside (i : ι) (j : J) : g i (e j) = f i j := e.injective.extend_apply _ _ _
  refine ⟨g,?_,?_⟩
  · intro i j u v
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [inside]
      apply bound
    · rw [outside _ j hj]
      simp
  · funext u
    symm
    unfold runK
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact sum_eq_zero fun v _ => by
        rw [prod_eq_zero (mem_univ i) (show g i j (u i) (v i) = 0 by rw [outside _ j hj]; rfl),
          zero_mul]
    · intro j
      simp only [inside]
end

abbrev Selector (k n : ℕ) := Fin n → Fin (2^k)

private def insertSel (S : I → Finset ι) (x : I → ℕ) (k n : ℕ) :
    Selector k n × Key (Axis (SupplyAxis S x 0) n) → Key (Axis (SupplyAxis S x k) n) :=
  fun p i a => (p.1 a, (p.2 i a).2)

private def eraseSel (S : I → Finset ι) (x : I → ℕ) (k n : ℕ) (i : ι)
    (y : Axis (SupplyAxis S x k) n i) : Axis (SupplyAxis S x 0) n i :=
  fun a => (0,(y a).2)

private theorem unique_zero_sel (u v : Fin (2^0)) : u = v := by
  haveI : Subsingleton (Fin (2^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

private theorem erase_insert (p : Selector k n × Key (Axis (SupplyAxis S x 0) n)) (i : ι) :
    eraseSel S x k n i (insertSel S x k n p i) = p.2 i := by
  funext a
  exact Prod.ext (unique_zero_sel _ _) rfl

private theorem insert_inj [Nonempty ι] : Function.Injective (insertSel S x k n) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro p q he
  apply Prod.ext
  · exact congrArg (fun y : Key (Axis (SupplyAxis S x k) n) => fun a => (y i₀ a).1) he
  · funext i
    rw [← erase_insert p i, ← erase_insert q i, he]

variable [Fintype I] [DecidableEq ι]

private theorem power_insert (p : Selector k n × Key (Axis (SupplyAxis S x 0) n)) :
    power (supply S x k).entries n (insertSel S x k n p) =
      power (supply S x 0).entries n p.2 := by
  classical
  apply prod_congr rfl
  intro a _
  rw [supply_entry, supply_entry]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    have back := h.map (l := 0) (fun _ => 0)
    have eq : (fun i => ((0 : Fin (2^0)), (p.2 i a).2)) = fun i => p.2 i a :=
      funext fun i => Prod.ext (unique_zero_sel _ _) rfl
    rw [← eq]
    exact back
  · intro h
    exact h.map (l := k) (fun _ => p.1 a)

private theorem zero_outside (y : Key (Axis (SupplyAxis S x k) n))
    (hy : y ∉ Set.range (insertSel S x k n)) : power (supply S x k).entries n y = 0 := by
  classical
  by_contra ne
  have has (a : Fin n) : UniformWord S x k (fun i => y i a) := by
    have nz := prod_ne_zero_iff.mp ne a (mem_univ _)
    rw [supply_entry] at nz
    exact of_not_not (fun h => nz (if_neg h))
  choose j p v hp using has
  apply hy
  refine ⟨(j, fun i => eraseSel S x k n i (y i)),?_⟩
  funext i a
  exact Prod.ext (congrArg Prod.fst (hp a i)).symm rfl

variable [Fintype ι] [Nonempty ι]

/-- Each copy is assigned to an external index and a selector word.
The site maps read this word directly on the larger supply. -/
theorem pack_maps [Fintype J] [Fintype L]
    {f : Local K A (Axis (supply S x 0).axis n) J}
    (bound : ∀ i j u v, ‖f i j u v‖ ≤ 2^h)
    (cap : Fintype.card J ≤ Fintype.card L * 2^(k*n)) :
    ∃ g : Local K A (Axis (supply S x k).axis n) L, (∀ i j u v, ‖g i j u v‖ ≤ 2^h) ∧
      runK g (power (supply S x k).entries n) = runK f (power (supply S x 0).entries n) := by
  have room : Fintype.card J ≤ Fintype.card (L × Selector k n) := by
    rwa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  obtain ⟨e,he,eq⟩ := pad_maps (Y := power (supply S x 0).entries n) bound room
  let g : Local K A (Axis (supply S x k).axis n) L :=
    fun i j u v => e i (j,fun a => (v a).1) u (eraseSel S x k n i v)
  refine ⟨g,fun i j u v => he _ _ _ _,?_⟩
  rw [← eq]
  funext u
  symm
  unfold runK
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_of_injective _ insert_inj
  · intro y hy
    rw [zero_outside y hy, Rat.cast_zero, mul_zero]
  · intro p
    rw [power_insert]
    simp only [g, erase_insert]
    rfl

theorem Rep.pack {U : Data K A}
    (p : Rep (power (supply S x 0).entries n) U m h) (cap : m ≤ l * 2^(k*n)) :
    Rep (power (supply S x k).entries n) U l h := by
  obtain ⟨J,_,f,hj,hf,rfl⟩ := p
  obtain ⟨g,hg,eq⟩ := pack_maps (L := Fin l) (k := k) hf
    (by rw [Fintype.card_fin]; exact hj.trans cap)
  exact ⟨Fin l,inferInstance,g,(Fintype.card_fin _).le,hg,eq⟩

#print axioms pack_maps
#print axioms Rep.pack
end ATG.Lift
