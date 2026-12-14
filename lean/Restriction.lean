import Bounds

/-!
A restriction is independent of its sparse presentation. Passing to a sum
over all keys makes the composition of arbitrary local matrices explicit.
All identities are proved over a field, including for empty coordinate types.
-/

noncomputable section
namespace ATG

open LocalMaps Classical

variable {n : ℕ} {K : Type} [Field K]
variable {A B C : Fin n → Type}

namespace LocalMaps

private theorem product_fin (f : Fin n → K) :
    productOver f (List.finRange n) = ∏ i, f i := by
  have hp (xs : List (Fin n)) : productOver f xs = (xs.map f).prod := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp only [productOver, List.map, List.prod_cons, ih]
  rw [hp, ← List.prod_toFinset f (List.nodup_finRange n)]
  simp

private theorem sum_list {X : Type} (f : X → K) (xs : List X) :
    sumOver f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [sumOver, List.map, List.sum_cons, ih]

variable [∀ i, Fintype (A i)]

/-- Canonical presentation. Zero entries are allowed in a sparse witness. -/
def entries (T : Tensor A K) : Sparse A K :=
  (Finset.univ : Finset (Key A)).toList.map (fun k => (k, T k))

theorem coeff_entries (T : Tensor A K) : coeff (entries T) = T := by
  letI : DecidableEq (Key A) := fun x y => Classical.propDecidable (x = y)
  funext j
  rw [coeff, sum_list, entries, List.map_map, Finset.sum_map_toList]
  exact Fintype.sum_ite_eq j T

/-- The action of a family of local matrices on all coefficients. -/
def transform (M : Maps A B K) (T : Tensor A K) : Tensor B K :=
  fun j => ∑ k : Key A, T k * ∏ i, M i (j i) (k i)

/-- Every sparse computation agrees with the full coordinate sum. -/
theorem contract_eq_transform (M : Maps A B K) (xs : Sparse A K) :
    contract (List.finRange n) M xs = transform M (coeff xs) := by
  letI : DecidableEq (Key A) := fun x y => Classical.propDecidable (x = y)
  funext j
  induction xs with
  | nil => simp [contract, transform, coeff, sumOver]
  | cons p ps ih =>
    change p.2 * productOver (fun i => M i (j i) (p.1 i)) (List.finRange n) +
        contract (List.finRange n) M ps j =
      ∑ k : Key A, ((if k = p.1 then p.2 else 0) + coeff ps k) * ∏ i, M i (j i) (k i)
    rw [product_fin, ih]
    simp [transform, add_mul, Finset.sum_add_distrib, ite_mul]

/-- Reordering, combining or splitting entries does not affect contraction
as long as the accumulated coefficient at each key is unchanged. -/
theorem contract_congr (M : Maps A B K) {xs ys : Sparse A K}
    (h : coeff xs = coeff ys) :
    contract (List.finRange n) M xs = contract (List.finRange n) M ys := by
  rw [contract_eq_transform, contract_eq_transform, h]

theorem restriction_iff_transform (T : Tensor A K) (U : Tensor B K) :
    Restriction (List.finRange n) T U ↔ ∃ M : Maps A B K, transform M T = U := by
  constructor
  · rintro ⟨xs, M, source, target⟩
    exact ⟨M, by rw [← source, ← contract_eq_transform, target]⟩
  · rintro ⟨M, h⟩
    exact ⟨entries T, M, coeff_entries T, by rw [contract_eq_transform, coeff_entries, h]⟩

variable [∀ i, Fintype (B i)]

/-- Matrix multiplication separately at each site. -/
def composeMaps (M : Maps A B K) (N : Maps B C K) : Maps A C K :=
  fun i j k => ∑ b : B i, M i b k * N i j b

/-- Contraction factors through the product of the local matrix products. -/
theorem transform_compose (M : Maps A B K) (N : Maps B C K) (T : Tensor A K) :
    transform (composeMaps M N) T = transform N (transform M T) := by
  funext j
  unfold transform composeMaps
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]

end LocalMaps

theorem Sends.refl (T : Placed n K) : Sends T T := by
  let s : (i : Fin n) → Fin (T.dim i) → Fin (T.dim i) := fun _ j => j
  have laws : Laws K := ⟨one_mul, mul_one, zero_mul, mul_zero⟩
  refine ⟨entries T.data, selection s, coeff_entries _, ?_⟩
  funext j
  rw [contract_selection laws _ List.mem_finRange, coeff_entries]
  rfl

theorem Sends.trans {T U V : Placed n K} (h : Sends T U) (g : Sends U V) :
    Sends T V := by
  unfold Sends at *
  obtain ⟨M, hm⟩ := (restriction_iff_transform _ _).mp h
  obtain ⟨N, hn⟩ := (restriction_iff_transform _ _).mp g
  apply (restriction_iff_transform _ _).mpr
  exact ⟨composeMaps M N, by rw [transform_compose, hm, hn]⟩

/-- Under mutual restriction every member of the family agrees on the two
tensors, so taking a supremum preserves the equality. -/
theorem spectralValue_eq_of_mutual {F : Type} (P : Family n K F)
    {T U : Placed n K} (h : Sends T U) (g : Sends U T) :
    spectralValue P T = spectralValue P U := by
  have he : (fun f => P.H f T) = (fun f => P.H f U) := by
    funext f
    exact le_antisymm (P.mono f _ _ g) (P.mono f _ _ h)
  exact congrArg iSup he

/-- Carry the same two labels through a change of local bases. -/
def Certificate.transport {T U : Placed n K} (c : Certificate T)
    (h : Sends T U) (g : Sends U T) : Certificate U :=
  ⟨c.lower, c.upper, g.trans c.extract, c.build.trans h⟩

#print axioms LocalMaps.contract_congr
#print axioms LocalMaps.transform_compose
#print axioms Sends.refl
#print axioms Sends.trans
#print axioms spectralValue_eq_of_mutual
#print axioms Certificate.transport

end ATG
