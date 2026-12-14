import FluxReadings
import FluxMinor
import FluxRank

/-! The two-terminal flux functional for arbitrary signed boundary codes.
A and C are the readings on the first terminal for opposite directions.
The second terminal contributes B and D, respectively. -/
noncomputable section
namespace ATG.Flux
open ATG.Boundary ATG.Modular Real Filter Asymptotics

structure Code where
  X : Type
  Y : Type
  A : Type
  B : Type
  C : Type
  D : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [fa : Fintype A]
  [fb : Fintype B]
  [fc : Fintype C]
  [na : Nonempty A]
  [nb : Nonempty B]
  [nc : Nonempty C]
  M : Matrix X Y ℤ
  a : X → A
  b : Y → B
  c : X → C
  d : Y → D
  ab : Function.Bijective (fun p : {p : X × Y // M p.1 p.2 ≠ 0} => (a p.val.1,b p.val.2))
  cd : Function.Bijective (fun p : {p : X × Y // M p.1 p.2 ≠ 0} => (c p.val.1,d p.val.2))
  unit : ∀ x y, M x y ≠ 0 → M x y = 1 ∨ M x y = -1

attribute [instance] Code.fx Code.fy Code.fa Code.fb Code.fc Code.na Code.nb Code.nc

namespace Code
variable (W : Code)

def size := Fintype.card W.A * Fintype.card W.B
theorem pos : 0 < W.size := Nat.mul_pos Fintype.card_pos Fintype.card_pos

def flux (distance : ℝ) := distance * (bits W.A - bits W.C)

theorem extract :
    ∃ r : ℕ, 0 < r ∧ r ≤ W.size ∧ Fintype.card W.A ≤ r * Fintype.card W.C ∧
      ∃ (rows : Fin r → W.X) (cols : Fin r → W.Y) (sign : Fin r → ℤ),
        (∀ i, sign i = 1 ∨ sign i = -1) ∧
        ∀ i j, sign i * W.M (rows i) (cols j) = if i=j then 1 else 0 :=
  signed_fiber W.M W.a W.b W.c W.d W.ab W.cd W.unit

theorem charge {r : ℕ} {distance : ℝ} (hd : 0 ≤ distance)
    (hr : 0 < r) (bound : Fintype.card W.A ≤ r * Fintype.card W.C) :
    W.flux distance ≤ logRank distance r := by
  have hp : 0 < (Fintype.card W.A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < (Fintype.card W.C : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := log_le_log hp (show (Fintype.card W.A : ℝ) ≤ r * (Fintype.card W.C : ℝ)
    by exact_mod_cast bound)
  rw [log_mul (by positivity) hc.ne'] at h
  unfold flux ATG.Boundary.bits logRank
  rw [← sub_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith)
    (log_pos (by norm_num)).le) hd

def toll (distance : ℝ) (b : ℕ) :=
  distance * (log (4 * (2+(b:ℝ))) / log 2)

theorem paid {r s b : ℕ} {distance : ℝ} (hd : 0 ≤ distance) (hr : 0 < r)
    (h : (r:ℝ) ≤ (4 * (2+(b:ℝ))) * s) :
    logRank distance r ≤ logRank distance s + toll distance b := by
  have pos : (0:ℝ) < r := by exact_mod_cast hr
  have hs := pos_of_mul_pos_right (pos.trans_le h) (by positivity)
  have hh := log_le_log pos h
  rw [log_mul (by positivity) hs.ne',add_comm] at hh
  unfold logRank toll
  rw [← mul_add,← add_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh
    (log_pos (by norm_num)).le) hd

/-- Entrywise high precision suffices for all the extracted minors at once.
The number of support words, not the whole ambient dimension, enters here. -/
theorem small_enough {N : ℕ → ℕ} (W : ℕ → Code) (Z : ∀ i, Matrix (W i).X (W i).Y ℝ)
    (grow : Tendsto N atTop atTop)
    (sizeBound : (fun i => log ((W i).size : ℝ)) =O[atTop] (fun i => (N i:ℝ)))
    (error : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x y,
      |((W i).M x y : ℝ) - Z i x y| ≤ exp (-c * N i)) :
    ∀ᶠ i in atTop, ∀ x y, |((W i).M x y : ℝ) - Z i x y| ≤ (1/4:ℝ)/(W i).size := by
  obtain ⟨K,hK,hsize⟩ := sizeBound.exists_pos
  filter_upwards [hsize.bound, error (K+4) (by positivity),
    grow.eventually (eventually_ge_atTop 1)] with i hr he hn x y
  apply (he x y).trans
  have hp : (0:ℝ) < (W i).size := by exact_mod_cast (W i).pos
  have hn' : (1:ℝ) ≤ N i := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N i))] at hr
  rw [← log_le_log_iff (exp_pos _) (by positivity : (0:ℝ) < (1/4:ℝ)/(W i).size),
    log_exp, log_div (by norm_num) hp.ne', one_div, log_inv]
  linarith only [(le_abs_self _).trans hr, hn',
    log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

#print axioms extract
#print axioms charge
#print axioms paid
#print axioms small_enough

/-- Exact finite inequality for an ordinary real approximant. -/
theorem ordinary {distance : ℝ} (hd : 0 ≤ distance) (Z : Matrix W.X W.Y ℝ)
    (err : ∀ x y, |(W.M x y : ℝ) - Z x y| ≤ (1/2:ℝ)/W.size) :
    W.flux distance ≤ logRank distance Z.rank := by
  obtain ⟨r,hr,le,bd,rows,cols,sign,hs,hm⟩ := W.extract
  have lt : (0:ℝ) < r := by exact_mod_cast hr
  have sub := signed_rank W.M rows cols sign hr hs hm Z
    (fun x y => (err x y).trans (div_le_div_of_nonneg_left (by norm_num) lt (by exact_mod_cast le)))
  apply (W.charge hd hr bd).trans
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log lt (Nat.cast_le.mpr sub))
      (log_pos (by norm_num)).le) hd

/-- The lattice perturbation may have arbitrary magnitude. -/
theorem grid {distance : ℝ} (hd : 0 ≤ distance) {base b q : ℕ} (hb : 2 ≤ base)
    (A H : Matrix W.X W.Y ℤ) (hq : 1 ≤ q)
    (err : ∀ x y, |(W.M x y : ℝ) - Radix.perturbed base A H b q x y| ≤ (1/4:ℝ)/W.size) :
    W.flux distance ≤ logRank distance (Radix.scaled base A b).rank + toll distance b := by
  obtain ⟨r,hr,le,bd,rows,cols,sign,hs,hm⟩ := W.extract
  have lt : (0:ℝ) < r := by exact_mod_cast hr
  have rank := signed_grid_rank W.M rows cols sign hr hs hm base hb A H hq
    (fun x y => (err x y).trans (div_le_div_of_nonneg_left (by norm_num) lt (by exact_mod_cast le)))
  exact (W.charge hd hr bd).trans (paid hd hr rank)

variable (W : ℕ → Code) {N : ℕ → ℕ} {distance : ℝ}

/-- For high precision without divisibility the flux is reached eventually. -/
theorem ordinary_flux (hd : 0 ≤ distance) (Z : ∀ i, Matrix (W i).X (W i).Y ℝ)
    (grow : Tendsto N atTop atTop)
    (sizeBound : (fun i => log ((W i).size : ℝ)) =O[atTop] (fun i => (N i:ℝ)))
    (error : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x y,
      |((W i).M x y : ℝ) - Z i x y| ≤ exp (-c * N i)) :
    ∀ᶠ i in atTop, (W i).flux distance ≤ logRank distance (Z i).rank := by
  filter_upwards [small_enough W Z grow sizeBound error] with i hi
  exact (W i).ordinary hd _ fun x y => (hi x y).trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem grid_flux (hd : 0 ≤ distance) {base : ℕ} (hb : 2 ≤ base) {b q : ℕ → ℕ}
    (A H : ∀ i, Matrix (W i).X (W i).Y ℤ)
    (grow : Tendsto N atTop atTop)
    (sizeBound : (fun i => log ((W i).size : ℝ)) =O[atTop] (fun i => (N i:ℝ)))
    (hq : ∀ᶠ i in atTop, 1 ≤ q i)
    (den : (fun i => log (2+(b i:ℝ))) =o[atTop] (fun i => (N i:ℝ)))
    (error : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x y,
      |((W i).M x y : ℝ) - Radix.perturbed base (A i) (H i) (b i) (q i) x y| ≤ exp (-c * N i)) :
    (fun i => max 0 ((W i).flux distance -
      logRank distance (Radix.scaled base (A i) (b i)).rank)) =o[atTop] (fun i => (N i:ℝ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) (den.const_mul_left (3*distance/log 2))
  filter_upwards [hq,small_enough W _ grow sizeBound error] with i hi he
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have le := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2 + b i by linarith [Nat.cast_nonneg (α := ℝ) (b i)])
  refine max_le (mul_nonneg (by positivity) (hp.le.trans le)) ?_
  apply (sub_le_iff_le_add'.mpr ((W i).grid hd hb (A i) (H i) hi he)).trans
  rw [toll, log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,
    log_pow,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  push_cast
  linarith only [mul_le_mul_of_nonneg_left le hd]

#print axioms ordinary_flux
#print axioms grid_flux
end Code
end ATG.Flux
