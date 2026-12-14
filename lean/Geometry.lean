import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Planar half-perimeters for a placement of at most three sites. A segment is
traversed twice. For three sites the triangular tour also handles collinearity.
-/

noncomputable section
namespace ATG.Geometry

abbrev Point := ℝ × ℝ

def distance (p q : Point) : ℝ :=
  Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

@[simp] theorem distance_self (p : Point) : distance p p = 0 := by
  simp [distance]

theorem distance_comm (p q : Point) : distance p q = distance q p := by
  unfold distance
  congr 1
  ring

/-- Sum over ordered pairs. Each edge occurs twice and a segment's single
edge already has length equal to its half-perimeter. -/
def halfPerimeter (p : Fin 3 → Point) (S : Finset (Fin 3)) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, distance (p i) (p j)) / (if S.card = 3 then 4 else 2)

@[simp] theorem halfPerimeter_singleton (p : Fin 3 → Point) (i : Fin 3) :
    halfPerimeter p {i} = 0 := by simp [halfPerimeter]

theorem halfPerimeter_pair (p : Fin 3 → Point) (i j : Fin 3) (h : i ≠ j) :
    halfPerimeter p {i,j} = distance (p i) (p j) := by
  norm_num [halfPerimeter, h, distance_comm (p j) (p i)]

theorem halfPerimeter_univ (p : Fin 3 → Point) :
    halfPerimeter p Finset.univ =
    (distance (p 0) (p 1) + distance (p 1) (p 2) + distance (p 2) (p 0)) / 2 := by
  have sites : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  norm_num [halfPerimeter, sites, h₀₁, h₀₂, h₁₂, distance_comm (p 1) (p 0),
    distance_comm (p 2) (p 1), distance_comm (p 0) (p 2)]
  ring

def vertices : Fin 3 → Point :=
  ![(0, 0), (1, 0), (1/2, Real.sqrt 3 / 2)]

def unitTriangle := halfPerimeter vertices

theorem unit_edge (i j : Fin 3) (h : i ≠ j) : distance (vertices i) (vertices j) = 1 := by
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [vertices, distance, div_pow, sq] at h ⊢

theorem unitTriangle_pair (S : Finset (Fin 3)) (h : S.card = 2) :
    unitTriangle S = 1 := by
  obtain ⟨i, j, ne, rfl⟩ := Finset.card_eq_two.mp h
  exact (halfPerimeter_pair vertices i j ne).trans (unit_edge i j ne)

theorem unitTriangle_univ : unitTriangle Finset.univ = 3 / 2 := by
  rw [unitTriangle, halfPerimeter_univ, unit_edge 0 1 (by decide),
    unit_edge 1 2 (by decide), unit_edge 2 0 (by decide)]
  norm_num

#print axioms halfPerimeter_univ
#print axioms unitTriangle_pair
#print axioms unitTriangle_univ

end ATG.Geometry
