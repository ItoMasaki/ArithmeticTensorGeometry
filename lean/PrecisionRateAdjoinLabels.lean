import PrecisionRateAdjoin
import LiftSelector

/-! Adding unused sites preserves a label-to-supply comparison. All
sites, including new ones, see the selector and branch tag. Any one
old site determines these two fields on every contributing input. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder ATG.Lift Finset
open scoped Classical

variable {ι κ I : Type} (e : ι ↪ κ) (S : I → Finset ι)

private abbrev mapped (p : I) := (S p).map e

private theorem absent {a : κ} (off : a ∉ Set.range e) (p : I) :
    a ∉ mapped e S p := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact off ⟨i,hi⟩

private def pullLabel (t : I → ℕ) (i : ι)
    (u : Readings (mapped e S) (fun p => 2^t p) (e i)) :
    Readings S (fun p => 2^t p) i :=
  fun p hi => u p (mem_map.mpr ⟨i,hi,rfl⟩)

private theorem agree_iff (t : I → ℕ) (u : Key (Readings (mapped e S) (fun p => 2^t p))) :
    Agree (mapped e S) (fun p => 2^t p) u ↔
      Agree S (fun p => 2^t p) (fun i => pullLabel e S t i (u (e i))) := by
  constructor
  · intro h p i j hi hj
    exact h p (e i) (e j) (mem_map.mpr ⟨i,hi,rfl⟩) (mem_map.mpr ⟨j,hj,rfl⟩)
  intro h p a b ha hb
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  exact h p i j hi hj

variable (x : I → ℕ) (k : ℕ)

private def pullBranch (i : ι) (v : SupplyAxis (mapped e S) x k (e i)) :
    SupplyAxis S x k i :=
  (v.1,⟨v.2.1,fun hi => v.2.2 (mem_map.mpr ⟨i,hi,rfl⟩)⟩)

private def pushBranch (i : ι) (y : SupplyAxis S x k i) :
    SupplyAxis (mapped e S) x k (e i) :=
  (y.1,⟨y.2.1,fun hi => y.2.2 ((mem_map' e).mp hi)⟩)

variable (o : ι)

private def pushKey (y : Key (SupplyAxis S x k)) : Key (SupplyAxis (mapped e S) x k) :=
  fillSites e (B := SupplyAxis (mapped e S) x k)
    (fun i => pushBranch e S x k i (y i))
    (fun _ off => ((y o).1,⟨(y o).2.1,fun h => (absent e S off _ h).elim⟩))

private theorem recover_key (y : Key (SupplyAxis S x k)) (i : ι) :
    pullBranch e S x k i (pushKey e S x k o y (e i)) = y i := by
  rw [pushKey,fillSites_old]
  rfl

private theorem push_uniform (j : Fin (2^k)) (p : I) (v : Fin (2^x p)) :
    pushKey e S x k o (fun _ => (j,⟨p,fun _ => v⟩)) =
      fun _ => (j,⟨p,fun _ => v⟩) := by
  funext a
  by_cases h : a ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [pushKey,fillSites_old]
    rfl
  rw [pushKey,fillSites_new _ _ _ _ h]
  exact Prod.ext rfl (congrArg (Sigma.mk p) (funext fun ha => (absent e S h p ha).elim))

private theorem uniform_iff (y : Key (SupplyAxis S x k)) :
    UniformWord (mapped e S) x k (pushKey e S x k o y) ↔ UniformWord S x k y := by
  constructor
  · rintro ⟨j,p,v,hy⟩
    refine ⟨j,p,v,fun i => ?_⟩
    exact (recover_key e S x k o y i).symm.trans
      (congrArg (pullBranch e S x k i) (hy (e i)))
  rintro ⟨j,p,v,hy⟩
  rw [funext hy,push_uniform]
  exact ⟨j,p,v,fun _ => rfl⟩

variable [Fintype I] [DecidableEq I] [DecidableEq ι] [DecidableEq κ]

private def extendLabels (t : I → ℕ) :
    SiteExtension e (target S t) (supply S x k)
      (target (mapped e S) t) (supply (mapped e S) x k) where
  read := pullLabel e S t
  target_value u := by
    simp only [target,labels]
    exact if_congr (agree_iff e S t u) rfl rfl
  pack := pushKey e S x k o
  decode := pullBranch e S x k
  recover := recover_key e S x k o
  supply_value y := by
    rw [supply_entry,supply_entry]
    exact if_congr (uniform_iff e S x k o y) rfl rfl
  cover v hv := by
    rw [supply_entry] at hv
    have uniform : UniformWord (mapped e S) x k v :=
      of_not_not fun h => hv (if_neg h)
    obtain ⟨j,p,a,h⟩ := uniform
    exact ⟨_,(push_uniform e S x k o j p a).trans (funext h).symm⟩

variable [Fintype ι] [Nonempty ι] [Fintype κ]

theorem adjoin_sites (e : ι ↪ κ) {S : I → Finset ι} {t x : I → ℕ} {k : ℕ}
    (rel : target S t ≤ supply S x k) :
    target (fun p => (S p).map e) t ≤ supply (fun p => (S p).map e) x k := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  exact (extendLabels e S x k o t).mono rel

#print axioms adjoin_sites
end ATG.Precision
