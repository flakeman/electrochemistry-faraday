import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Electrochemistry

/-- Physical parameters of an electrochemical cell (Faraday's law). -/
structure CellParams where
  F : ℝ          -- Faraday constant (C/mol)
  z : ℝ          -- electrons transferred per ion
  M : ℝ          -- molar mass (g/mol)
  V : ℝ          -- cell voltage (V)
  hF : 0 < F
  hz : 0 < z
  hM : 0 ≤ M
  hV : 0 ≤ V

/-- Total electric charge `Q = I * t` (coulombs). -/
def charge (I t : ℝ) : ℝ := I * t

/-- Moles of substance produced `n = Q / (z * F)`. -/
noncomputable def moles (p : CellParams) (Q : ℝ) : ℝ :=
  Q / (p.z * p.F)

/-- Mass deposited `m = n * M` (grams). -/
noncomputable def mass (p : CellParams) (Q : ℝ) : ℝ :=
  moles p Q * p.M

/-- Electrical energy consumed `E = V * Q` (joules). -/
def energy (p : CellParams) (Q : ℝ) : ℝ :=
  p.V * Q

/-- Charge is additive over two sequential time intervals at constant current. -/
theorem charge_additive (I t1 t2 : ℝ) :
    charge I (t1 + t2) = charge I t1 + charge I t2 := by
  dsimp only [charge]
  ring

/-- Deposited mass is additive over two sequential charge pulses. -/
theorem mass_additive (p : CellParams) (Q1 Q2 : ℝ) :
    mass p (Q1 + Q2) = mass p Q1 + mass p Q2 := by
  dsimp only [mass, moles]
  have hden : p.z * p.F ≠ 0 := ne_of_gt (mul_pos p.hz p.hF)
  field_simp [hden]

/-- Monotonicity: larger charge never produces less deposited mass. -/
theorem mass_monotone (p : CellParams) (Q1 Q2 : ℝ) (hQ : Q1 ≤ Q2) :
    mass p Q1 ≤ mass p Q2 := by
  dsimp only [mass, moles]
  have hden_pos : 0 < p.z * p.F := mul_pos p.hz p.hF
  have hdiv : Q1 / (p.z * p.F) ≤ Q2 / (p.z * p.F) :=
    div_le_div_of_nonneg_right hQ (le_of_lt hden_pos)
  exact mul_le_mul_of_nonneg_right hdiv p.hM

/-- End-to-end Faraday electrolysis theorem:
for two sequential intervals `t1, t2` at current `I`,
(1) total mass equals the sum of interval masses, and
(2) electrical energy equals `V * z * F * moles`. -/
theorem faraday_electrolysis_e2e (p : CellParams) (I t1 t2 : ℝ) :
    let Q := charge I (t1 + t2)
    mass p Q = mass p (charge I t1) + mass p (charge I t2) ∧
    energy p Q = p.V * p.z * p.F * moles p Q := by
  constructor
  · rw [charge_additive, mass_additive]
  · dsimp only [energy, moles]
    field_simp [ne_of_gt p.hz, ne_of_gt p.hF]

#print axioms faraday_electrolysis_e2e
#print axioms mass_monotone

end Electrochemistry
