# Faraday's Law of Electrolysis in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked formalization of **Faraday's Law of Electrolysis** over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`), proving charge additivity, mass additivity/monotonicity, and energy-moles conservation, accompanied by Python Monte Carlo verification (`10,000` random cells).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Chemistry & Materials / `Electrochemistry`

## Formalized Theorems (`Module/Proof.lean`)
1. `charge_additive` — `charge I (t1 + t2) = charge I t1 + charge I t2`.
2. `mass_additive` — `mass p (Q1 + Q2) = mass p Q1 + mass p Q2`.
3. `mass_monotone` — larger charge never produces less deposited mass.
4. **`faraday_electrolysis_e2e`** — end-to-end theorem combining mass additivity and `energy = V * z * F * moles`.

### Verification Status
- `lake env lean ElectrochemistryModel.lean` → **exit code `0`** (0 errors, 0 warnings, 0 `sorry`, 0 `admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Numerical Verification (`simulate.py`)
- **Copper electroplating (`1 h`, `z = 2`, `M = 63.546 g/mol`):** `I = 0.5 A → 0.5927 g`, `I = 1.0 A → 1.1855 g`, `I = 2.0 A → 2.371 g`.
- **Monte Carlo (`10,000` random cells):** `max_mass_additivity_error = 7.11e-15`, `max_energy_identity_error = 2.91e-11`.

![Faraday Mass](faraday_mass.png)

## Quick Start
```bash
git clone https://github.com/flakeman/electrochemistry-faraday.git
cd electrochemistry-faraday
lake env lean Module/Proof.lean
python simulate.py
```
