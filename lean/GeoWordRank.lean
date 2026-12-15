import GeoRoute
import GeoWords
import LiftObstruction

/-! Place all the factorizations side by side. The robust rank
inequality applies once to the entire sum, not to its individual
terms, so neither noise nor cancellations are split among the words. -/
noncomputable section
namespace ATG.Geo.Route
open ATG.ModOrder ATG.Precision ATG.Lift Finset
open scoped Classical

variable {ι I A J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Fintype A] [DecidableEq A] [Fintype J]
    {S : I → Finset ι} {T : A → Finset ι} {a b : A → ι}
    {P : Cuts ι} {t : A → ℕ} {x : I → ℕ} {n K k m q r : ℕ}

theorem word_rank (ha : ∀ i, a i ∈ T i) (hb : ∀ i, b i ∈ T i)
    (o : Oriented P T a b) (L : (Fin n → I) → Finset ι) (pos : ∀ w, 0 < P.w (L w))
    (f : Maps (Axis (PairAxis a b t) r) (Axis (supply S x k).axis n) J)
    (bound : Bounded K f) (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^m)
    (acc : Accuracy q (power (target (fun i => {a i,b i}) t).entries r)
      (run f (power (supply S x k).entries n)))
    (hq : 0 < q) (tiny : 4 * (2^(∑ i, t i))^r ≤ 2^q) :
    (2^(∑ i, t i))^r ≤ 4*(2+2*(Fintype.card ι*K+m)) * (Fintype.card J *
      ∑ w : Fin n → I, (2^Cuts.missing (L w) T t)^r *
        ∏ j, (2^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0))) := by
  have proper (w) : Cross (L w) univ :=
    Classical.byContradiction fun h => (pos w).ne' (P.proper _ h)
  obtain ⟨Y,β,inst,dec,card,blocks⟩ := supply_words S x k n L proper
  choose F G hf hg eq using fun w =>
    factor_word ha hb o (pos w) (Classical.choice (blocks w)) f bound size
  let D := Σ w, Ports T (L w) t r × (J × β w)
  let U (u : Rows t r) (p : D) := F p.1 u p.2
  let V (u : Rows t r) (p : D) := G p.1 u p.2
  have close (u v : Rows t r) :
      Close q (if u = v then 1 else 0) (∑ p, U u p * V v p) := by
    have h := near a b acc u v
    rw [matrix_sum f _ Y dec] at h
    simp_rw [eq] at h
    rw [Fintype.sum_sigma]
    exact h
  have small : 4 * Fintype.card (Rows t r) ≤ 2^q := by rwa [card_rows]
  letI : Nonempty (Rows t r) := ⟨fun _ _ => ⟨0,by positivity⟩⟩
  have le := Pair.factor_bound hq small U V (fun u p => hf p.1 u p.2)
    (fun v p => hg p.1 v p.2) close
  rw [card_rows,← two_mul] at le
  have count : Fintype.card D = Fintype.card J *
      ∑ w : Fin n → I, (2^Cuts.missing (L w) T t)^r *
        ∏ j, (2^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0)) := by
    rw [Fintype.card_sigma,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Fintype.card_prod,card_ports,Fintype.card_prod,card,mul_left_comm]
  rwa [count] at le

#print axioms word_rank
end ATG.Geo.Route
