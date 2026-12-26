import os
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

F = 96485.33212  # C/mol

def main():
    rng = np.random.default_rng(42)

    # Copper electroplating: Cu2+ + 2e- -> Cu (z=2, M=63.546 g/mol, V=2.0 V)
    z, M_cu, V = 2.0, 63.546, 2.0
    currents = [0.5, 1.0, 2.0]  # A
    t = np.linspace(0, 3600, 100)  # seconds (1 hour)

    fig, ax = plt.subplots(figsize=(8.0, 4.4), dpi=150)
    final_masses = {}
    for I in currents:
        Q = I * t
        m = (Q / (z * F)) * M_cu
        final_masses[f"I={I}A"] = round(float(m[-1]), 4)
        ax.plot(t / 60.0, m, linewidth=2.2, label=f"I = {I:.1f} А (итог: {m[-1]:.3f} г Cu)")
    ax.set_xlabel("Время электролиза (мин)")
    ax.set_ylabel("Осаждённая масса Cu (г)")
    ax.set_title("Закон Фарадея: масса меди от времени и тока (z=2)")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "faraday_mass.png"))
    plt.close(fig)

    # Monte Carlo: 10,000 random cells verifying additivity & energy identity
    N = 10000
    max_mass_err = 0.0
    max_energy_err = 0.0
    for _ in range(N):
        z_r = float(rng.integers(1, 5))
        M_r = float(rng.uniform(1.0, 250.0))
        V_r = float(rng.uniform(0.1, 5.0))
        I_r = float(rng.uniform(0.0, 10.0))
        t1 = float(rng.uniform(0.0, 1000.0))
        t2 = float(rng.uniform(0.0, 1000.0))
        Q1, Q2 = I_r * t1, I_r * t2
        Qt = I_r * (t1 + t2)
        m1 = (Q1 / (z_r * F)) * M_r
        m2 = (Q2 / (z_r * F)) * M_r
        mt = (Qt / (z_r * F)) * M_r
        n_tot = Qt / (z_r * F)
        E_lhs = V_r * Qt
        E_rhs = V_r * z_r * F * n_tot
        max_mass_err = max(max_mass_err, abs(mt - (m1 + m2)))
        max_energy_err = max(max_energy_err, abs(E_lhs - E_rhs))

    summary = {
        "copper_1hour_masses_g": final_masses,
        "monte_carlo": {
            "N": N,
            "max_mass_additivity_error": max_mass_err,
            "max_energy_identity_error": max_energy_err,
        },
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print(json.dumps(summary, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
