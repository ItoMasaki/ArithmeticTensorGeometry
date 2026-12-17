import ModularInsertLaws

/-! Recover a direct sum on all sites by sending one branch tag to
the new site. If one old site is at distance zero, the extra factor
costs one, so restriction preserves the full spectral point laws. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset
open scoped Classical

variable {ι J : Type} [DecidableEq ι] {m : ℕ}

private theorem wire_tag (i : ι) (c : J ↪ Fin (2^m)) (v : Option ι → J) :
    (diag {none,some i} m).entries (fun a _ => c (v a)) =
      if v none = v (some i) then 1 else 0 := by
  rw [diag_entry]
  apply if_congr _ rfl rfl
  constructor
  · exact fun h => c.injective (h none (some i) (by simp) (by simp))
  intro eq a b ha hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [eq]

variable [Fintype ι] (P : ModularPoint (Option ι))

/-- A wire to an old site encodes the branch index. A family of
cardinality zero is allowed and uses no bits. -/
theorem addSite_sum_wire_le (i : ι) [Nonempty ι] [Fintype J] (X : J → Based ι)
    (hm : Fintype.card J ≤ 2^m) :
    ∑ j, P.Φ (addSite (X j)) ≤ P.Φ (addSite (pointSum X)) * P.Φ (diag {none,some i} 1)^m := by
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin (2^m)) by rwa [Fintype.card_fin])
  let Y j := addSite (X j)
  let D := diag {none,some i} m
  let B (b : Bool) := cond b (addSite (pointSum X)) D
  let f : ∀ a, (pointSum Y).axis a → (addSite (pointSum X)).axis a
    | none, _ => ()
    | some _, x => x
  let e (a) (x : (pointSum Y).axis a) : (pointProd B).axis a
    | true => f a x
    | false => fun _ => c x.1
  have rel : pointSum Y ≤ pointProd B := by
    apply Rel.reindex (pointProd B).dyadic e
    intro u
    change _ = ∏ b, (B b).entries (fun a => e a (u a) b)
    rw [Fintype.prod_bool]
    exact (pointSum_addSite_entry X i u).trans
      (congrArg (fun r => (pointSum X).entries (fun a => u (some a)) * r)
        (wire_tag i c (fun a => (u a).1)).symm)
  have bound := P.mono rel
  rw [P.sum, P.product, Fintype.prod_bool] at bound
  rw [← P.on_diag]
  exact bound

/-- When the spectator is at distance zero from an old site, its
insertion preserves direct sums as well as tensor products. -/
theorem addSite_sum (i : ι) (h : P.Φ (diag {none,some i} 1) = 1)
    [Nonempty ι] [Fintype J] (X : J → Based ι) :
    P.Φ (addSite (pointSum X)) = ∑ j, P.Φ (addSite (X j)) := by
  apply le_antisymm (P.addSite_sum_le X)
  have le := P.addSite_sum_wire_le i X (Nat.lt_two_pow_self (n := Fintype.card J)).le
  simpa only [h, one_pow, mul_one] using le

/-- Restriction by deleting a distance-zero duplicate of site `i`. -/
def collapse (i : ι) (h : P.Φ (diag {none,some i} 1) = 1) : ModularPoint ι where
  Φ X := P.Φ (addSite X)
  mono := P.mono.comp addSite_mono
  product X := P.addSite_product X
  sum X := P.addSite_sum i h X

theorem collapse_diag (i : ι) (h : P.Φ (diag {none,some i} 1) = 1) (s : Finset ι) :
    (P.collapse i h).Φ (diag s 1) = P.Φ (diag (s.map Function.Embedding.some) 1) :=
  P.addSite_diag s

#print axioms addSite_sum_wire_le
#print axioms addSite_sum
#print axioms collapse
#print axioms collapse_diag
end ATG.Precision.ModularPoint
