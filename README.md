# Faraday's Law of Electrolysis Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655411.svg)](https://doi.org/10.5281/zenodo.25655411)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **Faraday's law of electrolysis**, multi-pulse charge conservation, Faradaic efficiency, and cell energy balance (`leanprover/lean4:v4.38.0-rc2`), accompanied by Python Monte Carlo verification (`10,000` random cells) and plots.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Chemistry & Materials / `Electrochemistry`

## Library Overview (`ElectrochemistryLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `CellParams`, `Pulse`, `ElectrolysisSummary`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `charge_nonneg` — non-negative current and duration yield non-negative charge.
2. `charge_additive` — additivity over sequential intervals.
3. `totalCharge_append` — additivity across concatenated pulse schedules.
4. `moles_additive` — linearity of moles produced.
5. `mass_additive` — linearity of deposited mass.
6. `mass_monotone` — monotonicity of mass in charge.
7. `mass_zero_charge` — zero charge yields zero mass.
8. `energy_additive` — electrical energy additivity.
9. `faradaic_efficiency_bound` — real mass lies in `[0, idealMass]` for efficiency `η ∈ [0, 1]`.
10. **`faraday_electrolysis_e2e`** — end-to-end theorem combining mass additivity, energy-moles identity, and non-negativity.

### Verification Status
- `lake env lean ElectrochemistryLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

![Faraday Mass](faraday_mass.png)

## Quick Start
```bash
git clone https://github.com/flakeman/electrochemistry-faraday.git
cd electrochemistry-faraday
lake env lean ElectrochemistryLibrary.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_electrochemistry_faraday,
  author = {Kulanov, Vladimir},
  title = {Faraday Law of Electrolysis Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655411},
  url = {https://github.com/flakeman/electrochemistry-faraday}
}
```
