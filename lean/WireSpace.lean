import WireScale
import WireTransfer

/-! Spectral charts for the auxiliary-wire theorem. A chart uses one
semiring at one placement. The global coordinate function glues charts,
and additional rules can relate different placements. -/
noncomputable section
namespace ATG.Wire
open Real

/-- The restriction sandwich is between the unit and a natural-number
diagonal tensor. No logarithm of a zero tensor is used. -/
structure Chart (T : Type) where
  R : Type
  [semiring : CommSemiring R]
  idx : R → T
  scale : T
  rel : R → R → Prop
  algebraic : Scale.Algebraic rel
  rank : R → ℕ
  bounds : ∀ x, x ≠ 0 → rel 1 x ∧ rel x (rank x : R)

attribute [instance] Chart.semiring

namespace Chart
variable {T : Type} (C : Chart T)

def Law : Rule T → Prop :=
  Scale.Law C.idx C.scale C.rel (fun x => log (C.rank x) / log 2)

def Spectral (h : T → ℝ) : Prop :=
  (h C.scale = 0 ∧ ∀ x : C.R, x ≠ 0 → h (C.idx x) = 0) ∨
  (0 < h C.scale ∧ ∃ φ : C.R →+* ℝ, (∀ x, 0 ≤ φ x) ∧
    (∀ x y, C.rel x y → φ x ≤ φ y) ∧
    ∀ x : C.R, x ≠ 0 → 0 < φ x ∧ h (C.idx x) = h C.scale * (log (φ x) / log 2))

theorem spectral_iff (h : T → ℝ) : C.Spectral h ↔ ∀ r, C.Law r → r.Holds h := by
  constructor
  · rintro (⟨hz,eq⟩ | ⟨hp,φ,_,mono,eq⟩)
    · exact Scale.of_zero C.algebraic hz eq
    · exact Scale.of_point C.algebraic φ mono C.rank C.bounds hp.le (fun x hx => (eq x hx).2)
  · exact Scale.classify C.algebraic

theorem closed : IsClosed {h | C.Spectral h} := by
  simp_rw [spectral_iff]
  exact Scale.closed (idx := C.idx) (scale := C.scale) (rel := C.rel)
    (cap := fun x => log (C.rank x) / log 2)

variable {E : Type} [DecidableEq T]

/-- A chart is local when every coordinate of every law lies in U. -/
def Supported (S : System E T) (U : Finset E) :=
  ∀ r, C.Law r → ∀ t ∈ r.uses, S.sites t ⊆ U

#print axioms spectral_iff
#print axioms closed
end Chart

variable {E T : Type} [DecidableEq T]

/-- The coverage condition applies on each finite placement. If a rule
can be read on U, its chart must also be available there or the rule must
be supplied by local compatibility. -/
structure Atlas (S : System E T) where
  charts : Set (Chart T)
  extra : Set (Rule T)
  laws : ∀ C ∈ charts, ∀ r, C.Law r → r ∈ S.rules
  compatibility : extra ⊆ S.rules
  cover : ∀ U : Finset E, ∀ r ∈ S.rules, (∀ t ∈ r.uses, S.sites t ⊆ U) →
    r ∈ extra ∨ ∃ C ∈ charts, C.Supported S U ∧ C.Law r

namespace Atlas
variable {S : System E T} (A : Atlas S)

/-- Only charts supported on the domain are required. -/
def Local (U : Finset E) (h : T → ℝ) :=
  (∀ C ∈ A.charts, C.Supported S U → C.Spectral h) ∧
  ∀ r ∈ A.extra, (∀ t ∈ r.uses, S.sites t ⊆ U) → r.Holds h

theorem local_iff (U : Finset E) (h : T → ℝ) :
    A.Local U h ↔ ∀ r ∈ S.rules, (∀ t ∈ r.uses, S.sites t ⊆ U) → r.Holds h := by
  constructor
  · intro loc r hr supp
    rcases A.cover U r hr supp with extra | ⟨C,hC,inside,law⟩
    · exact loc.2 r extra supp
    · exact (C.spectral_iff h).mp (loc.1 C hC inside) r law
  · intro ok
    exact ⟨fun C hC inside => (C.spectral_iff h).mpr fun r law =>
      ok r (A.laws C hC r law) (inside r law), fun r hr => ok r (A.compatibility hr)⟩

variable [PseudoMetricSpace E]

def Flat (h : T → ℝ) :=
  (∀ C ∈ A.charts, C.Spectral h) ∧ (∀ r ∈ A.extra, r.Holds h) ∧
  ∀ x y, h (S.wire x y) = dist x y

theorem flat_iff (h : T → ℝ) : A.Flat h ↔ S.Flat h := by
  classical
  constructor
  · rintro ⟨spec,compat,distances⟩
    refine ⟨?_,distances⟩
    intro r hr
    let U := r.uses.biUnion S.sites
    apply (A.local_iff U h).mp ⟨fun C hC _ => spec C hC,fun q hq _ => compat q hq⟩ r hr
    exact fun t ht z hz => Finset.mem_biUnion.mpr ⟨t,ht,hz⟩
  · intro flat
    exact ⟨fun C hC => (C.spectral_iff h).mpr fun r hr => flat.1 r (A.laws C hC r hr),
      fun r hr => flat.1 r (A.compatibility hr),flat.2⟩

#print axioms local_iff
#print axioms flat_iff

universe u
variable {Y : Type u} [PseudoMetricSpace Y] {U : Finset E}

/-- A nonexpansive map and a chartwise spectral evaluation of its image.
The map only needs to be defined on the finite test set. -/
structure Pullback (U : Finset E) (f : ↥U → Y) (h : T → ℝ) : Prop where
  short : ∀ x y, dist (f x) (f y) ≤ dist x y
  wire : ∀ x y : ↥U, h (S.wire x y) = dist (f x) (f y)
  spectral : A.Local U h
  nonnegative : ∀ t, S.sites t ⊆ U → 0 ≤ h t
  gather : ∀ o ∈ U, ∀ t, S.sites t ⊆ U →
    h t ≤ ∑ x ∈ S.sites t, S.load t x * h (S.wire x o)

theorem image {f : ↥U → Y} {h : T → ℝ} (p : A.Pullback U f h) : S.Image U h := by
  refine ⟨(S.tests_iff U h).mpr ⟨(A.local_iff U h).mp p.spectral,?_⟩,p.nonnegative,p.gather⟩
  intro x hx y hy
  exact (p.wire ⟨x,hx⟩ ⟨y,hy⟩).trans_le (p.short _ _)

def mappedCost (f : ↥U → Y) :=
  ∑ x ∈ U.attach, ∑ y ∈ U.attach, dist (f x) (f y)

theorem mappedCost_eq {f : ↥U → Y} {h : T → ℝ} (p : A.Pullback U f h) :
    mappedCost f = imageCost S.wire U h := by
  unfold mappedCost imageCost
  rw [← Finset.sum_attach U (fun x => ∑ y ∈ U, h (S.wire x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_attach U (fun y => h (S.wire x y))]
  exact Finset.sum_congr rfl fun y _ => (p.wire x y).symm

/-- The sites V and integer m are chosen before the target, map or
evaluation. One choice works simultaneously for all the listed tensors. -/
theorem simultaneous [DecidableEq E] {I : Type} [Fintype I] (t : I → T)
    (o : E) (seed : Finset E) (b : I → ℝ) {ε : ℝ} (he : 0 < ε)
    (flat : ∀ i h, A.Flat h → h (t i) ≤ b i) :
    ∃ V, seed ⊆ V ∧ o ∈ V ∧ (∀ i, S.sites (t i) ⊆ V) ∧
      ∃ m : ℕ, ∀ (Y : Type u) [PseudoMetricSpace Y] (f : ↥V → Y) (h : T → ℝ),
        A.Pullback V f h → ∀ i,
          h (t i) + m * mappedCost f ≤ b i + ε + m * cost V := by
  obtain ⟨V,sub,ho,sites,m,bound⟩ := S.simultaneous t o seed b he
    (fun i h ok => flat i h ((A.flat_iff h).mpr ok))
  refine ⟨V,sub,ho,sites,m,?_⟩
  intro Y inst f h p i
  rw [A.mappedCost_eq p]
  exact bound h (A.image p) i

#print axioms image
#print axioms mappedCost_eq
#print axioms simultaneous
end Atlas
end ATG.Wire
