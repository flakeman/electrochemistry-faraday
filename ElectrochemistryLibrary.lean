import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Faraday's Law of Electrolysis Library

An idiomatic Lean 4 / Mathlib4 formalization of **Faraday's law of electrolysis**,
multi-pulse charge conservation, Faradaic efficiency, and cell energy balance over `ℝ`.

## Main Definitions
* `CellParams`: Faraday constant `F > 0`, valence `z > 0`, molar mass `M ≥ 0`, voltage `V ≥ 0`.
* `Pulse`: A constant-current electrolysis interval `(I, t)` with `I ≥ 0, t ≥ 0`.
* `ElectrolysisSummary`: Bundled total charge, moles, deposited mass, and energy.
* `charge`, `totalCharge`, `moles`, `mass`, `energy`, `actualMass`.

## Main Results
* `charge_nonneg` / `charge_additive`: Basic properties of electric charge `Q = I * t`.
* `totalCharge_append`: Charge additivity across concatenated pulse schedules.
* `moles_additive` / `mass_additive`: Exact linearity of product moles and mass.
* `mass_monotone` / `mass_zero_charge`: Monotonicity and zero-charge baseline.
* `energy_additive`: Electrical energy additivity `E(Q₁ + Q₂) = E(Q₁) + E(Q₂)`.
* `faradaic_efficiency_bound`: For efficiency `η ∈ [0, 1]`, `0 ≤ actualMass ≤ idealMass`.
* `faraday_electrolysis_e2e`: End-to-end theorem combining mass additivity, energy-moles
  identity, and non-negativity over two sequential pulses.
-/

namespace Electrochemistry

/-- Physical parameters of an electrochemical cell (Faraday's law). -/
structure CellParams where
  /-- Faraday constant (C / mol). -/
  F : ℝ
  /-- Electrons transferred per ion. -/
  z : ℝ
  /-- Molar mass of the deposited species (g / mol). -/
  M : ℝ
  /-- Applied cell voltage (V). -/
  V : ℝ
  hF : 0 < F
  hz : 0 < z
  hM : 0 ≤ M
  hV : 0 ≤ V

/-- A single constant-current electrolysis pulse. -/
structure Pulse where
  /-- Electric current (A). -/
  I : ℝ
  /-- Duration (s). -/
  t : ℝ
  hI : 0 ≤ I
  ht : 0 ≤ t

/-- Summary bundle of an electrolysis run. -/
structure ElectrolysisSummary where
  Q : ℝ
  n : ℝ
  m : ℝ
  E : ℝ

/-- Electric charge `Q = I * t` (coulombs). -/
def charge (I t : ℝ) : ℝ := I * t

/-- Total charge delivered over a list of pulses. -/
def totalCharge : List Pulse → ℝ
  | [] => 0
  | p :: rest => charge p.I p.t + totalCharge rest

/-- Moles of substance produced `n = Q / (z * F)`. -/
noncomputable def moles (c : CellParams) (Q : ℝ) : ℝ :=
  Q / (c.z * c.F)

/-- Ideal deposited mass `m = n * M` (grams). -/
noncomputable def mass (c : CellParams) (Q : ℝ) : ℝ :=
  moles c Q * c.M

/-- Real deposited mass under Faradaic efficiency `η ∈ [0, 1]`. -/
noncomputable def actualMass (c : CellParams) (η Q : ℝ) : ℝ :=
  η * mass c Q

/-- Electrical energy consumed `E = V * Q` (joules). -/
def energy (c : CellParams) (Q : ℝ) : ℝ :=
  c.V * Q

/-- Bundle all key quantities for a given total charge `Q`. -/
noncomputable def summarize (c : CellParams) (Q : ℝ) : ElectrolysisSummary :=
  ⟨Q, moles c Q, mass c Q, energy c Q⟩

/-! ### Charge, Moles, Mass & Energy Properties -/

/-- Non-negative current and duration yield non-negative charge. -/
theorem charge_nonneg (I t : ℝ) (hI : 0 ≤ I) (ht : 0 ≤ t) : 0 ≤ charge I t :=
  mul_nonneg hI ht

/-- Charge is additive over two sequential intervals at constant current. -/
theorem charge_additive (I t1 t2 : ℝ) :
    charge I (t1 + t2) = charge I t1 + charge I t2 := by
  dsimp only [charge]; ring

/-- Total charge is additive across concatenated pulse schedules. -/
theorem totalCharge_append (xs ys : List Pulse) :
    totalCharge (xs ++ ys) = totalCharge xs + totalCharge ys := by
  induction xs with
  | nil => simp [totalCharge]
  | cons p rest ih =>
      simp only [List.cons_append, totalCharge, ih]
      ring

/-- Moles produced are additive in charge. -/
theorem moles_additive (c : CellParams) (Q1 Q2 : ℝ) :
    moles c (Q1 + Q2) = moles c Q1 + moles c Q2 := by
  dsimp only [moles]
  field_simp [ne_of_gt c.hz, ne_of_gt c.hF]

/-- Ideal deposited mass is additive in charge. -/
theorem mass_additive (c : CellParams) (Q1 Q2 : ℝ) :
    mass c (Q1 + Q2) = mass c Q1 + mass c Q2 := by
  dsimp only [mass, moles]
  field_simp [ne_of_gt c.hz, ne_of_gt c.hF]

/-- Larger charge never produces less deposited mass. -/
theorem mass_monotone (c : CellParams) (Q1 Q2 : ℝ) (hQ : Q1 ≤ Q2) :
    mass c Q1 ≤ mass c Q2 := by
  dsimp only [mass, moles]
  have hden : 0 < c.z * c.F := mul_pos c.hz c.hF
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ (le_of_lt hden)) c.hM

/-- Zero charge yields zero deposited mass. -/
theorem mass_zero_charge (c : CellParams) : mass c 0 = 0 := by
  simp [mass, moles]

/-- Electrical energy is additive in charge. -/
theorem energy_additive (c : CellParams) (Q1 Q2 : ℝ) :
    energy c (Q1 + Q2) = energy c Q1 + energy c Q2 := by
  dsimp only [energy]; ring

/-- Under Faradaic efficiency `η ∈ [0, 1]` and `Q ≥ 0`, real mass lies in `[0, idealMass]`. -/
theorem faradaic_efficiency_bound (c : CellParams) (η Q : ℝ)
    (hη_lo : 0 ≤ η) (hη_hi : η ≤ 1) (hQ : 0 ≤ Q) :
    0 ≤ actualMass c η Q ∧ actualMass c η Q ≤ mass c Q := by
  have hm_nn : 0 ≤ mass c Q := by
    rw [← mass_zero_charge c]
    exact mass_monotone c 0 Q hQ
  refine ⟨mul_nonneg hη_lo hm_nn, ?_⟩
  dsimp only [actualMass]
  nlinarith

/-! ### End-to-End Theorem -/

/-- **End-to-end Faraday electrolysis theorem**:
for two sequential intervals `t1, t2 ≥ 0` at current `I ≥ 0`,
total mass is additive, energy equals `V * z * F * moles`, and both mass and energy
are non-negative. -/
theorem faraday_electrolysis_e2e (c : CellParams) (I t1 t2 : ℝ)
    (hI : 0 ≤ I) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    let Q := charge I (t1 + t2)
    mass c Q = mass c (charge I t1) + mass c (charge I t2) ∧
    energy c Q = c.V * c.z * c.F * moles c Q ∧
    0 ≤ mass c Q ∧
    0 ≤ energy c Q := by
  have hQ_nn : 0 ≤ charge I (t1 + t2) := charge_nonneg I (t1 + t2) hI (by linarith)
  refine ⟨?_, ?_, ?_, mul_nonneg c.hV hQ_nn⟩
  · rw [charge_additive, mass_additive]
  · dsimp only [energy, moles]
    field_simp [ne_of_gt c.hz, ne_of_gt c.hF]
  · rw [← mass_zero_charge c]
    exact mass_monotone c 0 _ hQ_nn

#print axioms faraday_electrolysis_e2e
#print axioms totalCharge_append
#print axioms faradaic_efficiency_bound

end Electrochemistry
