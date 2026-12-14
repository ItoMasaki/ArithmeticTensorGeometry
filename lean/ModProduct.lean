import ModTrans

/-! Stability under local reindexing and tensor product. Tensoring a
witness with an identity carries its copy count unchanged. The precision
lost by multiplying with n copies of the fixed dyadic tensor is linear
in n and can be reserved in the original comparison. -/
noncomputable section
namespace ATG.ModOrder
open Filter Finset

variable {ι : Type} {A B C D : ι → Type} {J : Type}
    {X : Tensor A} {Y : Tensor B} {Z : Tensor C} {W : Tensor D}

def tensor (X : Tensor A) (Y : Tensor B) : Tensor (fun i => A i × B i) :=
  fun x => X (fun i => (x i).1) * Y (fun i => (x i).2)

theorem Dyadic.tensor (hx : Dyadic X) (hy : Dyadic Y) : Dyadic (ATG.ModOrder.tensor X Y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,fun x => (ha _).mul (hb _)⟩

/-- Split a word in the powered product into one powered word per factor. -/
def splitKeys (A B : ι → Type) (n : ℕ) :
    Key (Axis (fun i => A i × B i) n) ≃ Key (Axis A n) × Key (Axis B n) where
  toFun x := (fun i k => (x i k).1,fun i k => (x i k).2)
  invFun x i k := (x.1 i k,x.2 i k)
  left_inv _ := rfl
  right_inv _ := rfl

theorem power_tensor (X : Tensor A) (Y : Tensor B) (n : ℕ)
    (x : Key (Axis (fun i => A i × B i) n)) :
    power (tensor X Y) n x =
      power X n ((splitKeys A B n) x).1 * power Y n ((splitKeys A B n) x).2 := by
  unfold power tensor
  rw [prod_mul_distrib]
  rfl

def keepMaps (C : ι → Type) (n : ℕ) (f : Maps (Axis A n) (Axis B n) J) :
    Maps (Axis (fun i => A i × C i) n) (Axis (fun i => B i × C i) n) J :=
  fun i j x y => f i j (fun k => (x k).1) (fun k => (y k).1) *
    identity (Axis C n) i () (fun k => (x k).2) (fun k => (y k).2)

theorem bounded_keep (C : ι → Type) {n h : ℕ} {f : Maps (Axis A n) (Axis B n) J}
    (hf : Bounded h f) : Bounded h (keepMaps C n f) := by
  intro i j x y
  exact (hf i j (fun k => (x k).1) (fun k => (y k).1)).mul
    (bounded_identity (Axis C n) i () (fun k => (x k).2) (fun k => (y k).2))

theorem Close.mul_fixed {a b : ℕ} {x y z : ℚ} (eq : Close (a+b) x y) (hz : Height a z) :
    Close b (x*z) (y*z) := by
  obtain ⟨g,l,hg,hl,he⟩ := eq
  exact ⟨z*g,z*l,hg.scale hz,hl.scale hz,by rw [he]; ring⟩

theorem height_power {h : ℕ} (hh : ∀ x, Height h (X x))
    (n : ℕ) (x : Key (Axis A n)) : Height (h*n) (power X n x) := by
  have bound := Height.prod fun j : Fin n => hh (fun i => x i j)
  rw [Fintype.card_fin,Nat.mul_comm] at bound
  exact bound

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

theorem run_keep [Fintype J] (n : ℕ) (f : Maps (Axis A n) (Axis B n) J)
    (Y : Tensor B) (Z : Tensor C) (x : Key (Axis (fun i => A i × C i) n)) :
    run (keepMaps C n f) (power (tensor Y Z) n) x =
      run f (power Y n) ((splitKeys A C n) x).1 * power Z n ((splitKeys A C n) x).2 := by
  let u := ((splitKeys A C n) x).1
  let v := ((splitKeys A C n) x).2
  have ident : power Z n v =
      ∑ w : Key (Axis C n), (∏ i, identity (Axis C n) i () (v i) (w i)) * power Z n w := by
    have he := congrFun (run_identity (power Z n)) v
    simpa only [run, Fintype.sum_unique] using he.symm
  change _ = run f (power Y n) u * power Z n v
  rw [ident, run, run, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (splitKeys B C n)
  intro y
  rw [power_tensor]
  simp only [keepMaps,prod_mul_distrib]
  change _ = ((∏ i, f i j (u i) (((splitKeys B C n) y).1 i)) * _) * _
  rw [mul_mul_mul_comm]
  rfl

#print axioms run_keep


theorem Test.tensor_right {h r c K n : ℕ} (hh : ∀ z, Height h (Z z))
    (t : Test X Y r (h+c) K n) : Test (tensor X Z) (tensor Y Z) r c K n := by
  obtain ⟨J,_,f,count,bound,acc⟩ := t
  refine ⟨J,inferInstance,keepMaps C n f,count,bounded_keep C bound,?_⟩
  rw [add_mul] at acc
  intro x
  rw [power_tensor,run_keep]
  exact (acc _).mul_fixed (height_power hh n _)

theorem Rel.tensor_right (xy : Rel X Y) (hz : Dyadic Z) :
    Rel (tensor X Z) (tensor Y Z) := by
  refine ⟨xy.1.tensor hz,xy.2.1.tensor hz,?_⟩
  obtain ⟨h,hh⟩ := hz
  intro r hr c hc
  obtain ⟨K,ok⟩ := xy.2.2 r hr (h+c) (by positivity)
  exact ⟨K,ok.mono fun _ t => t.tensor_right hh⟩

/-- Arbitrary local coordinate selections use only entries of height zero. -/
theorem Rel.reindex (hy : Dyadic Y) (e : ∀ i, A i → B i)
    (eq : ∀ x, X x = Y (fun i => e i (x i))) : Rel X Y := by
  classical
  let f : Maps A B Unit := fun i _ x y => if e i x = y then 1 else 0
  have hf : Bounded 0 f := by
    intro i j x y
    unfold f
    split
    · exact Height.one _
    · exact Height.zero _
  have he : run f Y = X := by
    funext x
    unfold run
    rw [Fintype.sum_unique, sum_eq_single (fun i => e i (x i)), eq]
    · simp [f]
    · intro y _ ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
      rw [prod_eq_zero (mem_univ i) (show f i default (x i) (y i) = 0 from if_neg hi),
          zero_mul]
    · simp
  exact he ▸ Rel.of_bounded hy hf

theorem Rel.swap [∀ i, Fintype (A i)] (hx : Dyadic X) (hy : Dyadic Y) :
    Rel (tensor X Y) (tensor Y X) :=
  Rel.reindex (hy.tensor hx) (fun _ => Prod.swap) fun _ => mul_comm _ _

theorem Rel.tensor_left [∀ i, Fintype (A i)] (xy : Rel X Y) (hz : Dyadic Z) :
    Rel (tensor Z X) (tensor Z Y) :=
  (Rel.swap hz xy.1).trans ((xy.tensor_right hz).trans (Rel.swap xy.2.1 hz))

theorem Rel.tensor [∀ i, Fintype (D i)] (xy : Rel X Y) (zw : Rel Z W) :
    Rel (ATG.ModOrder.tensor X Z) (ATG.ModOrder.tensor Y W) :=
  (xy.tensor_right zw.1).trans (zw.tensor_left xy.2.1)

def Based.tensor (U V : Based ι) : Based ι where
  axis := fun i => U.axis i × V.axis i
  entries := ATG.ModOrder.tensor U.entries V.entries
  dyadic := U.dyadic.tensor V.dyadic

theorem Based.tensor_mono {U V P Q : Based ι} (uv : U ≤ V) (pq : P ≤ Q) :
    U.tensor P ≤ V.tensor Q :=
  Rel.tensor (X := U.entries) (Y := V.entries) (Z := P.entries) (W := Q.entries) uv pq

#print axioms Test.tensor_right
#print axioms Rel.tensor_right
#print axioms Rel.reindex
#print axioms Rel.swap
#print axioms Rel.tensor_left
#print axioms Rel.tensor
#print axioms Based.tensor_mono
end ATG.ModOrder
