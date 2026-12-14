import CompareBase

/-! A real point of a total semiring comparison. For each x take the
infimum of all rational upper bounds, expressed without division in the
semiring. Totality supplies brackets one grid step apart at every scale.
Addition and multiplication pass to the limit of those brackets. -/

noncomputable section
namespace ATG.Strassen
open Filter
open scoped Topology

variable {A : Type*} [CommSemiring A] {r : A → A → Prop}

namespace Cut

def upper (r : A → A → Prop) (x : A) : Set ℝ :=
  {z | ∃ m n : ℕ, 0 < n ∧ r ((n:A)*x) m ∧ z = (m:ℝ)/n}

def value (r : A → A → Prop) (x : A) : ℝ := sInf (upper r x)

private theorem inhabited (h : Laws r) (x : A) : (upper r x).Nonempty := by
  obtain ⟨m,hm⟩ := h.bound x
  exact ⟨_, m, 1, Nat.one_pos, by simpa only [Nat.cast_one,one_mul] using hm, rfl⟩

private theorem bounded (r : A → A → Prop) (x : A) : BddBelow (upper r x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m,n,_,_,rfl⟩
  positivity

theorem le (h : Laws r) {x y : A} (xy : r x y) : value r x ≤ value r y := by
  refine csInf_le_csInf (bounded r x) (inhabited h y) ?_
  rintro _ ⟨m,n,hn,hb,rfl⟩
  exact ⟨m,n,hn,h.trans (h.mul (h.refl _) xy) hb,rfl⟩

theorem of_upper {x : A} {m n : ℕ} (hn : 0 < n) (hm : r ((n:A)*x) m) :
    value r x ≤ (m:ℝ)/n :=
  csInf_le (bounded r x) ⟨m,n,hn,hm,rfl⟩

theorem of_lower (h : Laws r) (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n)
    {x : A} {m n : ℕ} (hn : 0 < n) (hm : r m ((n:A)*x)) :
    (m:ℝ)/n ≤ value r x := by
  apply le_csInf (inhabited h x)
  rintro _ ⟨p,k,hk,hp,rfl⟩
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)).mpr
  have cross : r ((m*k : ℕ):A) ((p*n : ℕ):A) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    refine h.trans (h.mul hm (h.refl (k:A))) ?_
    rw [mul_right_comm, mul_comm (n:A) (k:A), mul_right_comm]
    exact h.mul hp (h.refl _)
  exact_mod_cast nat _ _ cross

theorem of_nat (h : Laws r) (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n) (m : ℕ) :
    value r (m:A) = (m:ℝ) := by
  have eq : (1:ℕ) * (m:A) = m := by simp
  have a := of_upper (m := m) Nat.one_pos (show r ((1:ℕ) * (m:A)) m by rw [eq]; exact h.refl _)
  have b := of_lower h nat (m := m) Nat.one_pos (show r m ((1:ℕ) * (m:A)) by rw [eq]; exact h.refl _)
  simpa using le_antisymm a b

private theorem bracket (h : Laws r) (total : ∀ a b, r a b ∨ r b a) (y : A) :
    ∃ m : ℕ, r m y ∧ r y (↑(m+1 : ℕ) : A) := by
  classical
  have hb := h.bound y
  have top := Nat.find_spec hb
  cases he : Nat.find hb with
  | zero =>
    rw [he,Nat.cast_zero] at top
    exact ⟨0,by simpa using h.zero y,h.trans top (h.zero _)⟩
  | succ m =>
    rw [he] at top
    exact ⟨m,(total _ _).resolve_left (Nat.find_min hb (by rw [he]; exact Nat.lt_succ_self m)),top⟩

private theorem approx (h : Laws r) (total : ∀ a b, r a b ∨ r b a)
    (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n) (x : A) :
    ∃ u : ℕ → ℕ, (∀ n, r (u n) ((n:A)*x) ∧ r ((n:A)*x) ((u n+1 : ℕ):A)) ∧
      Tendsto (fun n => (u n : ℝ)/n) atTop (𝓝 (value r x)) ∧
      Tendsto (fun n => ((u n+1:ℕ):ℝ)/n) atTop (𝓝 (value r x)) := by
  choose u lo hi using fun n : ℕ => bracket h total ((n:A)*x)
  have up : ∀ᶠ n in atTop, value r x ≤ ((u n+1:ℕ):ℝ)/n :=
    (eventually_gt_atTop 0).mono fun n hn => of_upper hn (hi n)
  have down : ∀ᶠ n in atTop, (u n:ℝ)/n ≤ value r x :=
    (eventually_gt_atTop 0).mono fun n hn => of_lower h nat hn (lo n)
  have eps : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n => (u n:ℝ)/n) atTop (𝓝 (value r x)) := by
    have lower : Tendsto (fun n : ℕ => value r x - 1/(n:ℝ)) atTop (𝓝 (value r x)) :=
      by simpa using (tendsto_const_nhds (x := value r x)).sub eps
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ down
    filter_upwards [up] with n hn
    rwa [sub_le_iff_le_add,← add_div,← Nat.cast_one (R := ℝ),← Nat.cast_add]
  refine ⟨u,fun n => ⟨lo n,hi n⟩,lim,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using lim.add eps

theorem add (h : Laws r) (total : ∀ a b, r a b ∨ r b a)
    (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n) (x y : A) :
    value r (x+y) = value r x + value r y := by
  obtain ⟨u,hu,ulo,uhi⟩ := approx h total nat x
  obtain ⟨v,hv,vlo,vhi⟩ := approx h total nat y
  apply le_antisymm
  · apply ge_of_tendsto (uhi.add vhi)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div,← Nat.cast_add]
    apply of_upper hn
    rw [mul_add,Nat.cast_add]
    exact h.add (hu n).2 (hv n).2
  · apply le_of_tendsto (ulo.add vlo)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div,← Nat.cast_add]
    apply of_lower h nat hn
    rw [mul_add,Nat.cast_add]
    exact h.add (hu n).1 (hv n).1

theorem mul (h : Laws r) (total : ∀ a b, r a b ∨ r b a)
    (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n) (x y : A) :
    value r (x*y) = value r x * value r y := by
  obtain ⟨u,hu,ulo,uhi⟩ := approx h total nat x
  obtain ⟨v,hv,vlo,vhi⟩ := approx h total nat y
  apply le_antisymm
  · apply ge_of_tendsto (uhi.mul vhi)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul]
    apply of_upper (Nat.mul_pos hn hn)
    rw [Nat.cast_mul,mul_mul_mul_comm,Nat.cast_mul]
    exact h.mul (hu n).2 (hv n).2
  · apply le_of_tendsto (ulo.mul vlo)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul]
    apply of_lower h nat (Nat.mul_pos hn hn)
    rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm]
    exact h.mul (hu n).1 (hv n).1

end Cut

/-- A total comparison reflecting the order on natural scalars supplies
a monotone, normalized real-valued semiring homomorphism. -/
theorem real_point (h : Laws r) (total : ∀ a b, r a b ∨ r b a)
    (nat : ∀ m n : ℕ, r (m:A) n → m ≤ n) : Nonempty (Point r) := by
  let f : A →+* ℝ :=
    { toFun := Cut.value r
      map_zero' := by simpa using Cut.of_nat h nat 0
      map_one' := by simpa using Cut.of_nat h nat 1
      map_add' := Cut.add h total nat
      map_mul' := Cut.mul h total nat }
  exact ⟨f, fun hr => Cut.le h hr⟩

#print axioms Cut.le
#print axioms Cut.of_upper
#print axioms Cut.of_lower
#print axioms Cut.of_nat
#print axioms Cut.add
#print axioms Cut.mul
#print axioms real_point
end ATG.Strassen
