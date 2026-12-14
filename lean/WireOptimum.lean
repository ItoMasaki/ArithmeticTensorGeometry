import WireSpace

/-! The flat optimum and its exact characterization by finite wire tests. -/
noncomputable section
namespace ATG.Wire.Atlas

variable {E T : Type} [PseudoMetricSpace E] [DecidableEq T]
  {S : System E T} (A : Atlas S)

/-- Hypotheses for the converse. Every flat is an allowed image under
the inclusion of any finite set. They are unnecessary for the forward test
when one starts with a pointwise bound on flats. -/
structure Gathering : Prop where
  nonnegative : ∀ h, A.Flat h → ∀ t, 0 ≤ h t
  move : ∀ h, A.Flat h → ∀ o t, h t ≤ ∑ x ∈ S.sites t, S.load t x * h (S.wire x o)

theorem inclusion (g : A.Gathering) (U : Finset E) {h : T → ℝ} (ok : A.Flat h) :
    A.Pullback U (fun x => (x : E)) h :=
  ⟨fun _ _ => le_rfl,fun x y => ok.2.2 x y,⟨fun C hc _ => ok.1 C hc,
   fun r hr _ => ok.2.1 r hr⟩,fun t _ => g.nonnegative h ok t,fun o _ t _ => g.move h ok o t⟩

theorem compact_flats (o : E) (g : A.Gathering) : IsCompact {h | A.Flat h} := by
  have closed : IsClosed {h | A.Flat h} := by
    simp_rw [A.flat_iff, System.Flat]
    rw [Set.setOf_and]
    simp_rw [Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun r => isClosed_iInter fun _ => r.closed)
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_apply _) continuous_const)
  apply (S.compact_box o).of_isClosed_subset closed
  intro h ok t
  refine ⟨g.nonnegative h ok t, (g.move h ok o t).trans_eq ?_⟩
  simp only [System.budget, show ∀ x y, h (S.wire x y) = dist x y from (A.flat_iff h).mp ok |>.2]

def optimum (t : T) : ℝ := sSup ((fun h => h t) '' {h | A.Flat h})

theorem attained (o : E) (g : A.Gathering) (ex : ∃ h, A.Flat h) (t : T) :
    ∃ h, A.Flat h ∧ h t = A.optimum t ∧ ∀ k, A.Flat k → k t ≤ h t := by
  obtain ⟨h,ok,top⟩ := (A.compact_flats o g).exists_isMaxOn ex (continuous_apply t).continuousOn
  refine ⟨h,ok,?_,fun k hk => top hk⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨h,ok,rfl⟩,by rintro _ ⟨k,hk,rfl⟩; exact top hk⟩

/-- Arbitrarily small slack is essential. The auxiliary points, wires
and multiplicity may depend on it, but must precede the map. -/
def Tested (o : E) (seed : Finset E) (t : T) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V, seed ⊆ V ∧ o ∈ V ∧ S.sites t ⊆ V ∧
    ∃ m : ℕ, ∀ (Y : Type) [PseudoMetricSpace Y] (f : ↥V → Y) (h : T → ℝ),
      A.Pullback V f h → h t + m * mappedCost f ≤ b + ε + m * cost V

theorem optimum_iff_tests [DecidableEq E] (o : E) (seed : Finset E)
    (g : A.Gathering) (ex : ∃ h, A.Flat h) (t : T) (b : ℝ) :
    A.optimum t ≤ b ↔ A.Tested o seed t b := by
  obtain ⟨k,ok,hk,top⟩ := A.attained o g ex t
  constructor
  · intro hb ε he
    obtain ⟨V,sub,ho,cov,m,test⟩ := A.simultaneous (fun _ : Unit => t) o seed
      (fun _ => b) he (fun _ h im => (top h im).trans (hk.trans_le hb))
    exact ⟨V,sub,ho,cov (),m,fun Y _ f h p => test Y f h p ()⟩
  · intro tests
    by_contra! bad
    obtain ⟨V,_,_,_,m,test⟩ := tests ((A.optimum t-b)/2) (by linarith)
    have inc := A.inclusion g V ok
    have eq : imageCost S.wire V k = cost V := by simp only [imageCost,cost,ok.2.2]
    have exactTest := test E _ k inc
    rw [A.mappedCost_eq inc,eq,hk] at exactTest
    linarith

#print axioms compact_flats
#print axioms attained
#print axioms optimum_iff_tests
end ATG.Wire.Atlas
