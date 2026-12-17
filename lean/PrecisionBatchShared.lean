import PrecisionBatchView

/-! The output tag word can identify a class of input words. When one
branch reaches all sites, its array can carry the remaining tag bits in
addition to its own symbols. The required header length may vary between
classes. -/
noncomputable section
namespace ATG.Precision.Batching
open ATG.ModOrder Finset
open scoped Classical

variable {ι I : Type} {k n l m : ℕ} {x y : I → ℕ}

private def arrayCode [DecidableEq I] (x : I → ℕ) (a : Tag I k n) (p : I) :
    ArrayAt x a p ≃ Fin (2^(Fintype.card (Fiber a p) * x p)) :=
  Fintype.equivOfCardEq (by
    unfold ArrayAt
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,mul_comm])

private theorem code_with_header [DecidableEq I] (a : Tag I k n) (u : Tag I l m) (p : I)
    (d : ℕ) (header : Fin (2^d))
    (room : Fintype.card (Fiber a p) * x p + d ≤ Fintype.card (Fiber u p) * y p) :
    ∃ enc : ArrayAt x a p ↪ ArrayAt y u p, ∀ v,
      (arrayCode y u p (enc v)).val % 2^d = header.val := by
  have fit : 2^(Fintype.card (Fiber a p) * x p) * 2^d ≤
      2^(Fintype.card (Fiber u p) * y p) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) room
  let send (v : ArrayAt x a p) := finProdFinEquiv (arrayCode x a p v,header)
  let put (v : ArrayAt x a p) := (arrayCode y u p).symm (Fin.castLE fit (send v))
  have inj : Function.Injective put := by
    intro v w eq
    have vals := congrArg Fin.val ((arrayCode y u p).symm.injective eq)
    have he : send v = send w := Fin.ext vals
    exact (arrayCode x a p).injective (congrArg Prod.fst (finProdFinEquiv.injective he))
  refine ⟨⟨put,inj⟩,fun v => ?_⟩
  change (arrayCode y u p (put v)).val % 2^d = _
  rw [show arrayCode y u p (put v) = Fin.castLE fit (send v) from
    (arrayCode y u p).apply_symm_apply _]
  change (header.val + 2^d * (arrayCode x a p v).val) % 2^d = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt header.isLt]

theorem reindex_shared [Fintype I] [DecidableEq I] [DecidableEq ι] [Nonempty ι] [Fintype ι]
    (S : I → Finset ι) {h : I} (full : S h = univ)
    (f : Tag I k n → Tag I l m) (b : Tag I k n → ℕ)
    (tag : ∀ a, Fin (2^b a))
    (same : ∀ a a', f a = f a' → b a = b a')
    (sep : ∀ a a', f a = f a' → (tag a).val = (tag a').val → a = a')
    (room : ∀ a p, Fintype.card (Fiber a p) * x p + (if p = h then b a else 0) ≤
        Fintype.card (Fiber (f a) p) * y p) :
    ∃ e : ∀ i, Axis (supply S x k).axis n i → Axis (supply S y l).axis m i,
      ∀ z, power (supply S x k).entries n z =
        power (supply S y l).entries m (fun i => e i (z i)) := by
  have fits (a : Tag I k n) (p : I) :
      ∃ enc : ArrayAt x a p ↪ ArrayAt y (f a) p, p = h → ∀ v,
        (arrayCode y (f a) p (enc v)).val % 2^b a = (tag a).val := by
    by_cases hp : p = h
    · exact (code_with_header a (f a) p (b a) (tag a) (by simpa [hp] using room a p)).imp
        (fun _ hm _ => hm)
    obtain ⟨enc,_⟩ := code_with_header (x := x) (y := y) a (f a) p 0 ⟨0,by decide⟩
      (by simpa [hp] using room a p)
    exact ⟨enc,fun h => (hp h).elim⟩
  choose enc msg using fits
  have recover (i : ι) (a : Tag I k n) (v : Payload x a) (u : Tag I l m) (w : Payload y u)
      (eq : read S i (f a) (fun p => enc a p (v p)) = read S i u w) :
      (arrayCode y u h (w h)).val % 2^b a = (tag a).val := by
    obtain rfl := tag_eq S eq
    have symb := (read_eq S _ _ _ _).mp eq h (by rw [full]; exact mem_univ _)
    rw [← symb]
    exact msg a h rfl _
  apply reindex_detect S f enc
  intro i j a a' v v' u w eq eq'
  have agree := (tag_eq S eq).trans (tag_eq S eq').symm
  apply sep _ _ agree
  rw [← recover i a v u w eq,← recover j a' v' u w eq',same a a' agree]

#print axioms reindex_shared
end ATG.Precision.Batching
