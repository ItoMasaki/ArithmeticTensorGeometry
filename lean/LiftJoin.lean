import LiftCore

/-! Apply independent local restrictions on two disjoint groups of positions.
The shuffle may interleave both groups arbitrarily. The copy counts multiply
and the logarithmic bounds on local coefficients add. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {ι K : Type} [NormedField K] [CharZero K] {A B : ι → Type}
    {a b n m l h k : ℕ} {Y : Tensor B} {Z : Data K A}

def shuffleKeys (B : ι → Type) (e : Fin a ⊕ Fin b ≃ Fin n) :
    Key (Axis B n) ≃ Key (Axis B a) × Key (Axis B b) where
  toFun y := (fun i j => y i (e (.inl j)), fun i j => y i (e (.inr j)))
  invFun z i j := Sum.elim (z.1 i) (z.2 i) (e.symm j)
  left_inv y := by
    funext i j
    obtain ⟨u,rfl⟩ := e.surjective j
    cases u <;> simp
  right_inv z := by simp

theorem power_shuffle (Y : Tensor B) (e : Fin a ⊕ Fin b ≃ Fin n) (y : Key (Axis B n)) :
    power Y n y = power Y a ((shuffleKeys B e y).1) * power Y b ((shuffleKeys B e y).2) := by
  unfold power
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (B i)]

theorem Rep.join {U : Data K (Axis A a)} {V : Data K (Axis A b)}
    (p : Rep (power Y a) U m h) (q : Rep (power Y b) V l k) (e : Fin a ⊕ Fin b ≃ Fin n) :
    Rep (power Y n) (fun x : Key (Axis A n) =>
      U (fun i j => x i (e (.inl j))) * V (fun i j => x i (e (.inr j)))) (m*l) (h+k) := by
  obtain ⟨J,_,f,cf,hf,rfl⟩ := p
  obtain ⟨L,_,g,cg,hg,rfl⟩ := q
  refine ⟨J × L,inferInstance,fun i t x y =>
    f i t.1 (fun j => x (e (.inl j))) (fun j => y (e (.inl j))) *
    g i t.2 (fun j => x (e (.inr j))) (fun j => y (e (.inr j))), ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul cf cg
  · intro i t x y
    rw [norm_mul, pow_add]
    exact mul_le_mul (hf _ _ _ _) (hg _ _ _ _) (norm_nonneg _) (by positivity)
  · funext x
    unfold runK
    rw [Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (shuffleKeys B e)
    intro y
    rw [prod_mul_distrib, power_shuffle Y e y, Rat.cast_mul, mul_mul_mul_comm]
    rfl

theorem Rep.mul_pow (p : Rep (power Y a) (powK Z a) m h)
    (q : Rep (power Y b) (powK Z b) l k) :
    Rep (power Y (a+b)) (powK Z (a+b)) (m*l) (h+k) := by
  convert p.join q finSumFinEquiv using 1
  funext x
  unfold powK
  rw [← (finSumFinEquiv (m := a) (n := b)).prod_comp, Fintype.prod_sum_type]

#print axioms power_shuffle
#print axioms Rep.join
#print axioms Rep.mul_pow

/-- Place the restricted error factors exactly at the positions of a
retained word. Every other position carries one approximant factor. -/
theorem Rep.word {N : Data K A} (s : Finset (Fin b))
    (p : Rep (power Y s.card) (powK N s.card) m h)
    (q : Rep (power Y (b-s.card)) (powK Z (b-s.card)) l k) :
    Rep (power Y b) (fun x : Key (Axis A b) =>
      ATG.Precision.word (fun j => Z (fun i => x i j))
        (fun j => N (fun i => x i j)) s) (m*l) (h+k) := by
  let left := s.equivFin.symm
  let right : Fin (b - s.card) ≃ {i // i ∉ s} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl]; simp)).symm
  let e := (Equiv.sumCongr left right).trans (Equiv.sumCompl (fun i => i ∈ s))
  convert p.join q e using 1
  funext x
  unfold ATG.Precision.word powK
  rw [prod_subtype (p := fun i => i ∈ s) s (fun _ => Iff.rfl),
    prod_subtype (p := fun i => i ∉ s) (univ \ s) (by simp),
    ← left.prod_comp, ← right.prod_comp]
  rfl

#print axioms Rep.word
end ATG.Lift
