import ModTrans

/-! Extending a modular comparison along an injection of sites. The new
target ignores the added sites. A contributing input key has a unique
extension, so the added sites can all contract with ones. -/
noncomputable section
namespace ATG.ModOrder
open Finset
open scoped Classical

variable {ι κ : Type} (e : ι ↪ κ)

/-- An assignment on the embedded sites and a default on the other sites. -/
def fillSites {B : κ → Type} (g : ∀ i, B (e i)) (z : ∀ a, a ∉ Set.range e → B a)
    (a : κ) : B a :=
  if h : a ∈ Set.range e then cast (congrArg B h.choose_spec) (g h.choose) else z a h

theorem fillSites_old {B : κ → Type} (g : ∀ i, B (e i)) (z : ∀ a, a ∉ Set.range e → B a)
    (i : ι) : fillSites e g z (e i) = g i := by
  have hit : e i ∈ Set.range e := ⟨i,rfl⟩
  rw [fillSites,dif_pos hit]
  have aux (j : ι) (h : e j = e i) : cast (congrArg B h) (g j) = g i := by
    obtain rfl := e.injective h
    rfl
  exact aux _ hit.choose_spec

theorem fillSites_new {B : κ → Type} (g : ∀ i, B (e i)) (z : ∀ a, a ∉ Set.range e → B a)
    (a : κ) (h : a ∉ Set.range e) : fillSites e g z a = z a h :=
  dif_neg h

structure SiteExtension (X Y : Based ι) (U V : Based κ) where
  read : ∀ i, U.axis (e i) → X.axis i
  target_value : ∀ u, U.entries u = X.entries (fun i => read i (u (e i)))
  pack : Key Y.axis → Key V.axis
  decode : ∀ i, V.axis (e i) → Y.axis i
  recover : ∀ y i, decode i (pack y (e i)) = y i
  supply_value : ∀ y, V.entries (pack y) = Y.entries y
  cover : ∀ v, V.entries v ≠ 0 → v ∈ Set.range pack

namespace SiteExtension
variable {e} {X Y : Based ι} {U V : Based κ} (E : SiteExtension e X Y U V)
    {n : ℕ} {J : Type}

private def words (y : Key (Axis Y.axis n)) : Key (Axis V.axis n) :=
  fun a b => E.pack (fun i => y i b) a

private theorem words_inj (n : ℕ) : Function.Injective (E.words (n := n)) := by
  intro x y h
  funext i b
  have he := congrArg (fun w => E.decode i (w (e i) b)) h
  simp only [words,E.recover] at he
  exact he

private theorem words_cover (v : Key (Axis V.axis n)) (hv : power V.entries n v ≠ 0) :
    v ∈ Set.range E.words := by
  have each (b : Fin n) : ∃ y, E.pack y = fun a => v a b :=
    E.cover _ (fun bad => hv (prod_eq_zero (mem_univ b) bad))
  choose y hy using each
  exact ⟨fun i b => y b i,funext fun a => funext fun b => congrFun (hy b) a⟩

private def extendMaps (f : Maps (Axis X.axis n) (Axis Y.axis n) J) :
    Maps (Axis U.axis n) (Axis V.axis n) J :=
  fillSites e (B := fun a => J → Axis U.axis n a → Axis V.axis n a → ℚ)
    (fun i j u v => f i j (fun b => E.read i (u b)) (fun b => E.decode i (v b)))
    (fun _ _ _ _ _ => 1)

private theorem bound {h : ℕ} {f : Maps (Axis X.axis n) (Axis Y.axis n) J}
    (hf : Bounded h f) : Bounded h (E.extendMaps f) := by
  intro a j u v
  by_cases h : a ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [extendMaps,fillSites_old]
    exact hf _ _ _ _
  rw [extendMaps,fillSites_new _ _ _ _ h]
  exact Height.one _

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem evaluate [Fintype J] (f : Maps (Axis X.axis n) (Axis Y.axis n) J)
    (u : Key (Axis U.axis n)) :
    run f (power Y.entries n) (fun i b => E.read i (u (e i) b)) =
      run (E.extendMaps f) (power V.entries n) u := by
  unfold run
  refine sum_congr rfl fun j _ => ?_
  apply Fintype.sum_of_injective E.words (E.words_inj n)
  · intro v hv
    rw [of_not_not (fun h => hv (E.words_cover v h)),mul_zero]
  intro y
  have same : power V.entries n (E.words y) = power Y.entries n y :=
    prod_congr rfl fun b _ => E.supply_value (fun i => y i b)
  rw [same]
  congr 1
  apply Fintype.prod_of_injective e e.injective
  · intro a ha
    rw [extendMaps,fillSites_new _ _ _ _ ha]
  intro i
  rw [extendMaps,fillSites_old]
  simp only [words,E.recover]

include E in
private theorem lift_test {r c K : ℕ} (h : Test X.entries Y.entries r c K n) :
    Test U.entries V.entries r c K n := by
  obtain ⟨J,_,f,count,hf,acc⟩ := h
  refine ⟨J,inferInstance,E.extendMaps f,count,E.bound hf,?_⟩
  intro u
  have same : power U.entries n u = power X.entries n (fun i b => E.read i (u (e i) b)) :=
    prod_congr rfl fun b _ => E.target_value (fun a => u a b)
  rw [same,← E.evaluate f]
  exact acc _

include E in
theorem mono (h : X ≤ Y) : U ≤ V := by
  refine ⟨U.dyadic,V.dyadic,?_⟩
  intro r hr c hc
  obtain ⟨K,tests⟩ := h.2.2 r hr c hc
  exact ⟨K,tests.mono (fun _ t => E.lift_test t)⟩

#print axioms mono
end SiteExtension
end ATG.ModOrder
