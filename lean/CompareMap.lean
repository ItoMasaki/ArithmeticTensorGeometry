import CompareRing

/-! Extending scalars along a field homomorphism preserves ordinary
restriction of tensors and the semiring operations on their classes. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder

variable {ι K L : Type} [Field K] [Field L]
namespace Raw

def map (e : K →+* L) (X : Raw ι K) : Raw ι L :=
  ⟨X.axis, X.finite, fun x => e (X.entry x)⟩

@[simp] theorem map_entry (e : K →+* L) (X : Raw ι K) (x : Key X.axis) :
    (X.map e).entry x = e (X.entry x) := rfl

@[simp] theorem map_zero (e : K →+* L) :
    map e (0 : Raw ι K) = 0 := by
  change Raw.mk _ _ (fun _ => e 0) = Raw.mk _ _ (fun _ => 0)
  simp only [_root_.map_zero]
  rfl

@[simp] theorem map_one (e : K →+* L) :
    map e (1 : Raw ι K) = 1 := by
  change Raw.mk _ _ (fun _ => e 1) = Raw.mk _ _ (fun _ => 1)
  simp only [_root_.map_one]
  rfl

@[simp] theorem map_mul (e : K →+* L) (X Y : Raw ι K) :
    map e (X*Y) = map e X * map e Y := by
  change Raw.mk (fun i => X.axis i × Y.axis i) _ (fun z => e (X.entry (fun i => (z i).1) * Y.entry (fun i => (z i).2))) = _
  simp only [_root_.map_mul]
  rfl

variable [Fintype ι] [DecidableEq ι]

theorem map_test (e : K →+* L) (X : Raw ι K) (f : (i : ι) → X.axis i → K) :
    e (X.test f) = (X.map e).test (fun i x => e (f i x)) := by
  simp only [test, map_sum, _root_.map_mul, map_prod]
  rfl

theorem Res.map {X Y : Raw ι K} (h : X.Res Y) (e : K →+* L) :
    (X.map e).Res (Y.map e) := by
  obtain ⟨F,hF⟩ := h
  refine ⟨fun i x y => e (F i x y),fun x => ?_⟩
  rw [map_entry,hF,map_test]

theorem map_scatter (e : K →+* L) (X : Raw ι K) {B : ι → Type}
    (f : ∀ i, X.axis i → B i) (z : Key B) :
    e (X.scatter f z) = (X.map e).scatter f z := by
  simp only [scatter,map_test,apply_ite e,_root_.map_one,_root_.map_zero]

@[simp] theorem map_add (e : K →+* L) (X Y : Raw ι K) :
    map e (X+Y) = map e X + map e Y := by
  change Raw.mk _ _ (fun z => e (X.scatter (fun _ => Sum.inl) z +
    Y.scatter (fun _ => Sum.inr) z)) = _
  simp only [_root_.map_add,map_scatter]
  rfl

end Raw

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def extend (e : K →+* L) (a : Classes ι K) : Classes ι L := by
  refine Quotient.lift (fun X : Raw ι K => cls (X.map e)) ?_ a
  intro X Y h
  exact cls_eq.mpr ⟨h.1.map e, h.2.map e⟩

def baseChange (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (e : K →+* L) :
    Classes ι K →+* Classes ι L where
  toFun := extend e
  map_zero' := by
    change cls (Raw.map e (0 : Raw ι K)) = 0
    rw [Raw.map_zero,cls_zero]
  map_one' := by
    change cls (Raw.map e (1 : Raw ι K)) = 1
    rw [Raw.map_one,cls_one]
  map_add' a b := by
    obtain ⟨X,rfl⟩ := cls_surj a
    obtain ⟨Y,rfl⟩ := cls_surj b
    exact congrArg cls (Raw.map_add e X Y)
  map_mul' a b := by
    obtain ⟨X,rfl⟩ := cls_surj a
    obtain ⟨Y,rfl⟩ := cls_surj b
    exact congrArg cls (Raw.map_mul e X Y)

@[simp] theorem baseChange_cls (e : K →+* L) (X : Raw ι K) :
    baseChange ι e (cls X) = cls (X.map e) := rfl

theorem baseChange_mono (e : K →+* L) : Monotone (baseChange ι e) := by
  intro a b
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  intro h
  exact cls_le.mpr ((cls_le.mp h).map e)

#print axioms Raw.map_test
#print axioms Raw.Res.map
#print axioms baseChange
#print axioms baseChange_cls
#print axioms baseChange_mono
end ATG.Ordinary
