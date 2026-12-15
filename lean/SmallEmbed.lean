import SlicePin

/-! Pin the private letters independently in each tensor factor.
Injectivity allows coefficients on the reduced axes to be extended by
zero on all other readings. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision Finset

theorem pin_embedding {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
    (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) (n : ℕ) :
    ∃ e : (i : ι) → Axis (labels (core S) d).axis n i ↪ Axis (labels S d).axis n i,
      ∀ x, power (labels S d).entries n (fun i => e i (x i)) =
        power (labels (core S) d).entries n x := by
  obtain ⟨e,he⟩ := pin_injective S d hd
  refine ⟨fun i => ⟨fun u j => e i (u j),?_⟩,fun x => ?_⟩
  · intro u v h
    exact funext fun j => (e i).injective (congrFun h j)
  · exact prod_congr rfl fun j _ => he (fun i => x i j)

#print axioms pin_embedding
end ATG.Slices
