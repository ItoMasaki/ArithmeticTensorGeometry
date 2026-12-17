import PrecisionLabels

/-! Splitting each demand alphabet into blocks preserves agreement
exactly, including when some of the supports coincide. -/
namespace ATG.Precision
open ATG.ModOrder Finset
open scoped Classical

theorem target_unbatch {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
    (S : I → Finset ι) (t : I → ℕ) (r : ℕ) :
    ∃ f : (i : ι) → (target S (fun p => t p * r)).axis i → Fin r → (target S t).axis i,
      ∀ u, (target S (fun p => t p * r)).entries u =
        ∏ j, (target S t).entries (fun i => f i (u i) j) := by
  let d (p : I) := 2 ^ t p
  let e (p : I) := 2 ^ (t p * r)
  let block (p : I) : Fin (e p) ≃ (Fin r → Fin (d p)) :=
    Fintype.equivOfCardEq (by simp [d,e,Fintype.card_fun,pow_mul])
  let f : (i : ι) → Readings S e i → Fin r → Readings S d i :=
    fun _ v j p hp => block p (v p hp) j
  refine ⟨f,fun u => ?_⟩
  let y : Fin r → Key (Readings S d) := fun j i => f i (u i) j
  have eq : Agree S e u ↔ ∀ j, Agree S d (y j) := by
    constructor
    · intro h j p i k hi hk
      exact congrFun (congrArg (block p) (h p i k hi hk)) j
    · intro h p i k hi hk
      exact (block p).injective (funext fun j => h j p i k hi hk)
  change (if Agree S e u then (1:ℚ) else 0) = ∏ j, if Agree S d (y j) then 1 else 0
  by_cases all : ∀ j, Agree S d (y j)
  · rw [if_pos (eq.mpr all)]
    exact (prod_eq_one fun i _ => if_pos (all i)).symm
  · rw [if_neg (mt eq.mp all)]
    obtain ⟨j,bad⟩ := not_forall.mp all
    exact (prod_eq_zero (mem_univ j) (if_neg bad)).symm

#print axioms target_unbatch
end ATG.Precision
