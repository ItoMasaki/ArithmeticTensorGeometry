import GeoCut

/-! A binary choice of two exact tensor networks. The local factors
can only inspect the wires incident to the corresponding site. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {A : Fin 4 → Type} {I B : Type}

def Network (X : Tensor A) (S : I → Finset (Fin 4)) (Z : B → Type)
    [∀ b, Fintype (Z b)] [Fintype B] (edge : Fin 2 → B → I) (h : ℕ) : Prop :=
  ∃ f : (i : Fin 4) → Fin 2 → A i → ((b : B) → Z b) → ℚ,
    (∀ i a u z, Height h (f i a u z)) ∧
    (∀ i a u z z', (∀ b, i ∈ S (edge a b) → z b = z' b) → f i a u z = f i a u z') ∧
    ∀ u, X u = ∑ a, ∑ z, ∏ i, f i a (u i) z

variable [Fintype I]

abbrev Payload (Z : B → Type) (n : ℕ) := Fin n → (b : B) → Z b

/-- Selector words are globally visible. Nonzero supply entries force
the visible parts of all four payloads to agree on one global value. -/
def WireCode (S : I → Finset (Fin 4)) (x : I → ℕ) (Z : B → Type)
    (edge : Fin 2 → B → I) (n : ℕ) : Prop :=
  ∃ e : (i : Fin 4) → (Fin n → Fin 2) → Payload Z n → Axis (supply S x 1).axis n i,
    (∀ i w z w' z', e i w z = e i w' z' ↔
      w = w' ∧ ∀ j b, i ∈ S (edge (w j) b) → z j b = z' j b) ∧
    (∀ (w : Fin 4 → Fin n → Fin 2) (z : Fin 4 → Payload Z n),
      power (supply S x 1).entries n (fun i => e i (w i) (z i)) ≠ 0 →
      ∃ a v, ∀ i, e i (w i) (z i) = e i a v) ∧
    ∀ w z, power (supply S x 1).entries n (fun i => e i w z) = 1

variable {n : ℕ}

/-- Values of one wire at all positions with the same selector. -/
abbrev Batch (Z : B → Type) (w : Fin n → Fin 2) (g : Fin 2 × B) :=
  {j // w j = g.1} → Z g.2

/-- Slots allocated to the same batch must together determine its value. -/
def Slots (x : I → ℕ) (Z : B → Type) (edge : Fin 2 → B → I)
    (w : Fin n → Fin 2) : Prop :=
  ∃ (p : Fin n → I) (g : Fin n → Fin 2 × B)
    (enc : (j : Fin n) → Batch Z w (g j) → Fin (2^x (p j))),
    (∀ j, p j = edge (g j).1 (g j).2) ∧
    ∀ a (v u : Batch Z w a), (∀ j (e : g j = a),
      enc j (e.symm ▸ v) = enc j (e.symm ▸ u)) → v = u

end ATG.Geo
