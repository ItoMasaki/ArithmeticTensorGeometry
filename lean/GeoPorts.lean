import GeoRead
import GeoWordCost

/-! On a cut that does not separate the two endpoints, transmit the
missing input coordinate through the factorization index. The two sides
agree on exactly one such index for a live matrix entry. -/
noncomputable section
namespace ATG.Geo.Route
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [DecidableEq ι] (S : I → Finset ι) (L : Finset ι)
    (a b : I → ι) (t : I → ℕ) (n : ℕ)

abbrev Ports := Fin n → (i : I) → (¬Cross L (S i)) → Fin (2^t i)

omit [DecidableEq ι] in
theorem card_ports [Fintype I] [DecidableEq I] :
    Fintype.card (Ports S L t n) = (2^Cuts.missing L S t)^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_pi]
  congr 1
  unfold Cuts.missing
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases c : Cross L (S i)
  · rw [if_pos c,pow_zero]
    exact Fintype.card_eq_one_iff.mpr
      ⟨fun _ => ⟨0,by positivity⟩,fun f => funext fun z => False.elim (z c)⟩
  · rw [if_neg c]
    let e : (¬Cross L (S i) → Fin (2^t i)) ≃ Fin (2^t i) :=
      ⟨fun f => f c,fun v _ => v,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)

variable {t n}

def leftOK (u : Rows t n) (h : Ports S L t n) : Prop :=
  ∀ j i z, b i ∉ L ∨ a i = b i → h j i z = u j i

def rightOK (v : Rows t n) (h : Ports S L t n) : Prop :=
  ∀ j i z, b i ∈ L ∨ a i = b i → h j i z = v j i

def route (u v : Rows t n) : Ports S L t n :=
  fun j i _ => if b i ∈ L then v j i else u j i

theorem valid {u v : Rows t n} (ok : live a b u v) :
    leftOK S L a b u (route S L b u v) ∧ rightOK S L a b v (route S L b u v) := by
  constructor
  · rintro j i z (hi|eq)
    · exact if_neg hi
    · simp [route,ok j i eq]
  · rintro j i z (hi|eq)
    · exact if_pos hi
    · simp [route,ok j i eq]

variable {S L a b}

theorem unique {u v : Rows t n} {h : Ports S L t n}
    (hl : leftOK S L a b u h) (hr : rightOK S L a b v h) : h = route S L b u v := by
  funext j i z
  by_cases hi : b i ∈ L
  · exact (hr j i z (Or.inl hi)).trans (if_pos hi).symm
  · exact (hl j i z (Or.inl hi)).trans (if_neg hi).symm

variable [Fintype ι] {P : Cuts ι}

omit [DecidableEq ι] in
theorem is_live (o : Oriented P S a b) (pos : 0 < P.w L)
    {u v : Rows t n} {h : Ports S L t n}
    (hl : leftOK S L a b u h) (hr : rightOK S L a b v h) : live a b u v := by
  intro j i eq
  have z : ¬ Cross L (S i) := by
    intro c
    obtain ⟨l,r⟩ := o L pos i c
    exact r (eq ▸ l)
  exact (hl j i z (Or.inr eq)).symm.trans (hr j i z (Or.inr eq))

/-- Insert the auxiliary coordinates in the positions that would
otherwise require access to the other side's input. -/
def fill (h : Ports S L t n) : Rows t n :=
  fun j i => if z : ¬Cross L (S i) then h j i z else ⟨0,by positivity⟩

theorem split_input (ha : ∀ i, a i ∈ S i) (hb : ∀ i, b i ∈ S i)
    (o : Oriented P S a b) (pos : 0 < P.w L)
    {u v : Rows t n} {h : Ports S L t n}
    (hl : leftOK S L a b u h) (hr : rightOK S L a b v h) :
    mix L (input a b u (fill h)) (input a b (fill h) v) = input a b u v := by
  funext s j i hs
  by_cases eq : s = a i
  · subst s
    by_cases left : a i ∈ L
    · simp [mix,input,read,left]
    have z : ¬Cross L (S i) := fun c => left (o L pos i c).1
    have right : b i ∉ L := fun l => z ⟨⟨_, hb i,l⟩,_,ha i,left⟩
    simp only [mix,if_neg left,input,read,if_pos rfl,fill,dif_pos z]
    exact hl j i z (Or.inl right)
  · have es : s = b i := mem_singleton.mp ((mem_insert.mp hs).resolve_left eq)
    subst s
    by_cases left : b i ∈ L
    · have z : ¬Cross L (S i) := fun c => (o L pos i c).2 left
      simp only [mix,if_pos left,input,read,if_neg eq,fill,dif_pos z]
      exact hr j i z (Or.inl left)
    · simp [mix,input,read,left,eq]

#print axioms card_ports
#print axioms split_input
end ATG.Geo.Route
