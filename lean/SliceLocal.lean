import SignSlice
import LocalMaps

/-! Implement signed slicing with independent linear maps on the original
legs. Only the left terminal receives a sign depending on a row. -/
noncomputable section
namespace ATG.Slice
open ATG.LocalMaps ATG.Signed Finset Classical

variable {ι X Y : Type} {D : ι → Type}

/-- The two distinguished sites carry X and Y. Other sites carry
their original local alphabets on input and one letter on output. -/
def axes (X Y : Type) (D : ι → Type) : Option (Option ι) → Type
  | none => X
  | some none => Y
  | some (some j) => D j

def input (A : Matrix (X × Y) (Word D) ℝ) : Tensor (axes X Y D) ℝ :=
  fun k => A (k none, k (some none)) (fun j => k (some (some j)))

def output (ι : Type) (M : Matrix X Y ℝ) : Tensor (axes X Y (fun _ : ι => Unit)) ℝ :=
  fun k => M (k none) (k (some none))

def key (x : X) (y : Y) (v : Word D) : Key (axes X Y D)
  | none => x
  | some none => y
  | some (some j) => v j

private theorem sum_list {W : Type} (f : W → ℝ) (xs : List W) :
    sumOver f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [sumOver, List.map, List.sum_cons, ih]

private theorem prod_list {W : Type} (f : W → ℝ) (xs : List W) :
    productOver f xs = (xs.map f).prod := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [productOver, List.map, List.prod_cons, ih]

variable [Fintype ι]

def sites (ι : Type) [Fintype ι] : List (Option (Option ι)) :=
  none :: some none :: (univ : Finset ι).toList.map (fun j => some (some j))

theorem sites_cover (i : Option (Option ι)) : i ∈ sites ι := by
  rcases i with _ | (_ | j) <;> simp [sites]

theorem sites_nodup : (sites ι).Nodup := by
  have inj : Function.Injective (fun j : ι => some (some j)) := by
    intro i j eq
    simpa using eq
  simp [sites,List.Nodup.map inj (Finset.nodup_toList univ)]

def localSigns (Y : Type) (w : X → Word D) (s : Draw D) :
    Maps (axes X Y D) (axes X Y (fun _ : ι => Unit)) ℝ
  | none => fun x i => if x = i then (char s (w x) : ℝ) else 0
  | some none => fun y j => if y = j then 1 else 0
  | some (some j) => fun _ a => if s.2 j a then -1 else 1

private theorem signs_prod (s : Draw D) (v : Word D) :
    (∏ j, if s.2 j (v j) then (-1 : ℝ) else 1) = (char s v : ℝ) := by
  exact (char_real s v).symm

private theorem local_weight (w : X → Word D) (s : Draw D)
    (k : Key (axes X Y (fun _ : ι => Unit))) (p : X × Y) (v : Word D) :
    productOver (fun i => localSigns Y w s i (k i) (key p.1 p.2 v i)) (sites ι) =
      if ((k none, k (some none)) : X × Y) = p then
        (char s (w (k none)) : ℝ) * char s v else 0 := by
  rw [sites, productOver, productOver, prod_list, List.map_map, prod_map_toList]
  let x : X := k none
  let y : Y := k (some none)
  change (if x = p.1 then (char s (w x) : ℝ) else 0) *
    ((if y = p.2 then (1:ℝ) else 0) *
      ∏ j, if s.2 j (v j) then (-1 : ℝ) else 1) =
      if (x,y) = p then (char s (w x) : ℝ) * char s v else 0
  rw [signs_prod]
  rcases p with ⟨a,b⟩
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx,hy]

variable [Fintype X] [Fintype Y] [DecidableEq ι] [∀ j, Fintype (D j)]

def entries (A : Matrix (X × Y) (Word D) ℝ) : Sparse (axes X Y D) ℝ :=
  (univ : Finset ((X × Y) × Word D)).toList.map fun p =>
    (key p.1.1 p.1.2 p.2,A p.1 p.2)

theorem coeff_input (A : Matrix (X × Y) (Word D) ℝ) : coeff (entries A) = input A := by
  funext k
  rw [coeff, entries, sum_list, List.map_map, sum_map_toList]
  let p : (X × Y) × Word D := ((k none, k (some none)), fun j => k (some (some j)))
  have eq : k = key p.1.1 p.1.2 p.2 := by
    funext i
    rcases i with _ | (_ | j) <;> rfl
  rw [sum_eq_single p]
  · simp only [Function.comp_apply, if_pos eq]
    rfl
  · intro a _ ha
    apply if_neg
    intro e
    apply ha
    refine Prod.ext (Prod.ext (congrFun e none).symm (congrFun e (some none)).symm) ?_
    exact funext fun j => (congrFun e (some (some j))).symm
  · simp

theorem contract_reduce (w : X → Word D) (s : Draw D) (A : Matrix (X × Y) (Word D) ℝ) :
    contract (sites ι) (localSigns Y w s) (entries A) = output ι (reduce w s A) := by
  funext k
  rw [contract, entries, sum_list, List.map_map, sum_map_toList, Fintype.sum_prod_type]
  simp only [Function.comp_apply, local_weight]
  let p : X × Y := (k none, k (some none))
  rw [sum_eq_single p]
  · unfold output reduce
    rw [Matrix.of_apply, mul_sum]
    apply sum_congr rfl
    intro v _
    rw [if_pos (show ((k none,k (some none)) : X × Y) = p from rfl)]
    unfold p
    ring
  · intro a _ ha
    exact sum_eq_zero fun v _ => by rw [if_neg (Ne.symm ha),mul_zero]
  · simp

theorem reduce_restriction (w : X → Word D) (s : Draw D) (A : Matrix (X × Y) (Word D) ℝ) :
    Restriction (sites ι) (input A) (output ι (reduce w s A)) :=
  ⟨entries A,localSigns Y w s,coeff_input A,contract_reduce w s A⟩

#print axioms coeff_input
#print axioms contract_reduce
#print axioms reduce_restriction
end ATG.Slice
