import FlatGather
import LocalMaps

/-! A finite star of independent shared labels supplies an arbitrary
tensor by a single local map at the center. The site type is Option ι,
with center none and leaves some i. The center's output can have any
dimension, including one when it was added only for gathering. -/
noncomputable section
namespace ATG.Wire.Star
open ATG.LocalMaps Finset Classical
variable {ι K : Type} [Field K] {B : Option ι → Type}

abbrev Leaves (B : Option ι → Type) := (i : ι) → B (some i)

def source (B : Option ι → Type) : Option ι → Type
  | none => Leaves B
  | some i => B (some i)

def word (v : Leaves B) : Key (source B)
  | none => v
  | some i => v i

def join (b : B none) (v : Leaves B) : Key B
  | none => b
  | some i => v i

/-- The center emits all legs from the tensor's table of coefficients. -/
def maps (target : Tensor B K) : Maps (source B) B K
  | none => fun b v => target (join b v)
  | some _ => fun b a => if b = a then 1 else 0

private theorem sum_list {X : Type} (f : X → K) (xs : List X) :
    sumOver f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [sumOver, List.map, List.sum_cons, ih]

private theorem prod_list {X : Type} (f : X → K) (xs : List X) :
    productOver f xs = (xs.map f).prod := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [productOver, List.map, List.prod_cons, ih]

variable [Fintype ι]

def sites (ι : Type) [Fintype ι] : List (Option ι) :=
  none :: (univ : Finset ι).toList.map some

theorem site_cover (i : Option ι) : i ∈ sites ι := by
  cases i <;> simp [sites]

theorem site_nodup : (sites ι).Nodup := by
  simp [sites, List.Nodup.map (show Function.Injective (@some ι) by intro i j hij; simpa using hij)
    (Finset.nodup_toList univ)]

private theorem coincide (u v : Leaves B) :
    (∏ i, if u i = v i then (1 : K) else 0) = if u = v then 1 else 0 := by
  by_cases eq : u = v
  · simp [eq]
  rw [if_neg eq]
  have diff : ∃ i, u i ≠ v i := not_forall.mp fun h => eq (funext h)
  obtain ⟨i,hi⟩ := diff
  exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Product of one equality tensor per leaf, after grouping the
independent center legs into a tuple. -/
def tensor (B : Option ι → Type) (K : Type) [Field K] : Tensor (source B) K :=
  fun j => ∏ i : ι, if j (some i) = (j none : Leaves B) i then 1 else 0

variable [∀ i, Fintype (B (some i))]

def entries (B : Option ι → Type) [∀ i, Fintype (B (some i))]
    (K : Type) [Field K] : Sparse (source B) K :=
  (univ : Finset (Leaves B)).toList.map fun v => (word v,1)

theorem source_coeff : coeff (entries B K) = tensor B K := by
  letI : DecidableEq (Key (source B)) := fun x y => Classical.propDecidable (x = y)
  funext j
  rw [coeff, entries, sum_list, List.map_map, sum_map_toList]
  let u : Leaves B := fun i => j (some i)
  let v : Leaves B := j none
  change (∑ a : Leaves B, if j = word a then (1:K) else 0) =
    ∏ i, if u i = v i then 1 else 0
  rw [coincide, sum_eq_single v]
  · have eq : j = word v ↔ u = v := by
      constructor
      · intro h
        exact funext fun i => congrFun h (some i)
      · intro h
        funext x
        cases x with
        | none => rfl
        | some i => exact congrFun h i
    simp only [eq]
  · exact fun a _ ha => if_neg fun h => ha (congrFun h none).symm
  · simp

theorem contract_star (target : Tensor B K) :
    contract (sites ι) (maps target) (entries B K) = target := by
  funext j
  rw [contract, entries, sum_list, List.map_map, sum_map_toList]
  let u : Leaves B := fun i => j (some i)
  have term (v : Leaves B) :
      productOver (fun i => maps target i (j i) (word v i)) (sites ι) =
      if u = v then target j else 0 := by
    rw [sites, productOver, prod_list, List.map_map, prod_map_toList]
    change target (join (j none) v) * (∏ i, if u i = v i then (1 : K) else 0) = _
    rw [coincide]
    split
    · rename_i eq
      have out : join (j none) v = j := by
        funext x
        cases x with
        | none => rfl
        | some i => exact (congrFun eq i).symm
      rw [out,mul_one]
    · exact mul_zero _
  simp only [Function.comp_apply, one_mul,term]
  simp

theorem restriction (target : Tensor B K) :
    Restriction (sites ι) (tensor B K) target :=
  ⟨entries B K,maps target,source_coeff,contract_star target⟩

#print axioms source_coeff
#print axioms contract_star
#print axioms restriction
end ATG.Wire.Star

namespace ATG.Wire
open ATG.LocalMaps Real
variable {E T : Type} {S : System E T} {C : Chart T}

/-- A chart interpretation of the input and output spaces of a local map.
The caller identifies the product of independent labels in the chart and
interprets arbitrary local restrictions. No special star restriction is
required. A leaf located at the origin may use a repeated placement. -/
structure Presentation (C : Chart T) (S : System E T) (t : T) (o : E) where
  K : Type
  [field : Field K]
  B : Option ↥(S.sites t) → Type
  [finite : ∀ i, Fintype (B (some i))]
  [occupied : ∀ i, Nonempty (B (some i))]
  target : Tensor B K
  input : Tensor (Star.source B) K → C.R
  output : Tensor B K → C.R
  maps : ∀ X Y, Restriction (Star.sites ↥(S.sites t)) X Y → C.rel (output Y) (input X)
  nonzero : output target ≠ 0
  name : C.idx (output target) = t
  edge : ↥(S.sites t) → C.Labels
  binary : ∀ x, C.idx ((edge x).label 2) = S.wire x o
  load : ∀ x : ↥(S.sites t), S.load t x = log (Fintype.card (B (some x)) : ℝ) / log 2
  product : input (Star.tensor B K) = ∏ x, (edge x).label (Fintype.card (B (some x)))

def Presentation.star {t : T} {o : E} (p : Presentation C S t o) : C.Star S t o := by
  letI := p.field
  letI := p.finite
  letI := p.occupied
  refine ⟨p.output p.target,p.nonzero,p.name,p.edge,p.binary,
    (fun x => Fintype.card (p.B (some x))),fun _ => Fintype.card_pos,p.load,?_⟩
  rw [← p.product]
  exact p.maps _ _ (Star.restriction p.target)

namespace Atlas
variable [DecidableEq T] (A : Atlas S)

def Represented : Prop :=
  ∀ t o, ∃ C ∈ A.charts, Nonempty (Presentation C S t o)

theorem represented_stars (r : A.Represented) : A.StarCovered := by
  intro t o
  obtain ⟨C,mem,⟨p⟩⟩ := r t o
  exact ⟨C,mem,⟨p.star⟩⟩

theorem gathering_of_represented [PseudoMetricSpace E] (o : E) (r : A.Represented) :
    A.Gathering :=
  A.gathering_of_stars o (A.represented_stars r)

#print axioms Presentation.star
#print axioms gathering_of_represented
end Atlas
end ATG.Wire
