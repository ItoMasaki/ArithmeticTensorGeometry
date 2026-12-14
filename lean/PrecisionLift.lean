import ModSynthesis
import PrecisionBound
import PrecisionBranch
import PrecisionDigit
import PrecisionTruncate

/-! The part of diagonal lifting that remains is the construction of real
presentations on multiples of a fixed block. The conversion from these
presentations to the modular preorder is proved here for the actual targets. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [NormedField K] [CharZero K] {S : I → Finset ι}

omit [Fintype ι] in
theorem target_unit (S : I → Finset ι) (t : I → ℕ) :
    ∃ u, (target S t).entries u = 1 := by
  refine ⟨fun _ i _ => ⟨0, by positivity⟩, ?_⟩
  exact if_pos (fun _ _ _ _ _ => rfl)

/-- This equivalence isolates the unsolved step. The right side requires
real local maps with a magnitude bound, with no common denominator and
only for sufficiently large multiples of a chosen block length. -/
theorem lift_iff_real_blocks [Nonempty ι] (O : Spectrum S K) (lattice : Bool) (D : ℕ) :
    DiagonalLift O lattice D ↔
      LiftTo (fun U V => RealBlocks U.entries V.entries) O lattice D := by
  constructor
  · intro lift t x k b h Z grow ord sel tests err
    exact Rel.real_blocks (lift t x k b h Z grow ord sel tests err)
  · intro build t x k b h Z grow ord sel tests err
    exact (build t x k b h Z grow ord sel tests err).rel
      (target S t).dyadic (supply S x k).dyadic (target_unit S t)

/-- One return through the large exponent branch of the lattice proof.
The number of denominator-bearing positions that may be discarded is
computed from the actual denominator, block length and cutoff. -/
theorem large_digit {α : Type} [Fintype α] [DecidableEq α]
    {n b M h j D d : ℕ} {U : ℚ} (Z : α → ℤ) (A : α → ℚ)
    (hn : 0 < n) (hb : 0 < b) (high : (M+2)*n*b ≤ d)
    (hu : ∃ u : ℤ, U = u) (ha : ∀ i, ∃ v : ℤ, (D : ℚ)^h * A i = v) :
    let r := Branch.ceilDiv b (Branch.generations n h j)
    ∃ z : ℤ, (D : ℚ)^d * U * ∏ i, ((Z i : ℚ) - A i) = (D : ℚ)^(M*n*b) * z +
      ∑ s : Finset α with r ≤ s.card, (D : ℚ)^d * U *
        ((∏ i ∈ s, -A i) * ∏ i ∈ sᶜ, (Z i : ℚ)) := by
  intro r
  have room : M*n*b + h * (r-1) ≤ d := by
    have le := (Branch.quarter hn hb (Branch.budget hn h j).1 (r := r) rfl).1
    nlinarith only [high,le.trans (Nat.div_le_self _ _),Nat.zero_le (n*b)]
  simpa only [zpow_natCast] using
    digit_split (r := r) (M := M*n*b) (d := (d : ℤ)) Z A hu ha (Int.ofNat_le.mpr room)

#print axioms target_unit
#print axioms lift_iff_real_blocks
#print axioms large_digit
end ATG.Precision
