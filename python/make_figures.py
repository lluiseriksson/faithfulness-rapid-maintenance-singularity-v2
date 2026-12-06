"""Separated numerical diagnostic & vector PDF figure generator for:
  Lluis Eriksson,
  "Faithfulness, Not Algebra Type, Controls the Rapid-Maintenance Singularity" (v2),
  ARR-2026-6EVZ1F28PK8YDR6X.

NOTE: This diagnostic script is strictly separated from the zero-float exact
verifier `verify_zero_float.py`. It generates two publication-grade vector PDF
figures and a deterministic JSON diagnostic summary (seed = 20261206).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parents[1]
FIG_DIR = ROOT / "figures"
DATA_DIR = ROOT / "data"


def h2(p: np.ndarray | float) -> np.ndarray | float:
    p_arr = np.asarray(p, dtype=np.float64)
    out = np.zeros_like(p_arr)
    mask = (p_arr > 0.0) & (p_arr < 1.0)
    pm = p_arr[mask]
    out[mask] = -pm * np.log(pm) - (1.0 - pm) * np.log(1.0 - pm)
    return float(out) if np.ndim(p) == 0 else out


def bin_kl(p: np.ndarray | float, pi: float) -> np.ndarray | float:
    p_arr = np.asarray(p, dtype=np.float64)
    out = np.zeros_like(p_arr)
    m1 = p_arr > 0.0
    m2 = p_arr < 1.0
    out[m1] += p_arr[m1] * np.log(p_arr[m1] / pi)
    out[m2] += (1.0 - p_arr[m2]) * np.log((1.0 - p_arr[m2]) / (1.0 - pi))
    return float(out) if np.ndim(p) == 0 else out


def b_R_hat(omega: float, R: float = 0.5, n_quad: int = 2000) -> float:
    """Radial Fourier transform 4 pi int_0^R r^2 b_R(r) sin(omega r)/(omega r) dr."""
    u = np.linspace(1e-9, 1.0 - 1e-9, n_quad)
    r = R * u
    b = np.exp(-1.0 / (1.0 - u * u))
    if omega == 0.0:
        sinc = np.ones_like(r)
    else:
        sinc = np.sin(omega * r) / (omega * r)
    integrand = 4.0 * math.pi * (r * r) * b * sinc
    return float(np.trapezoid(integrand, r))


def solve_complex_volterra_ode(
    gamma: float,
    alpha: float,
    omega_detune: float,
    lam: float,
    beta: float,
    Omega: float,
    T: float,
    n_steps: int = 1200,
) -> dict[str, np.ndarray | float]:
    """Exact 2D complex linear ODE embedding for exponential kernel K(s) = gamma * exp(-(alpha + i*omega_detune)*s).

    Solves in van Hove time tau in [0, T]:
      dv/dtau = -w(tau),   dw/dtau = (gamma / lam^2) v(tau) - ((alpha + i*omega_detune) / lam^2) w(tau),
      v(0) = 1, w(0) = 0,
    and exact thermal injection z_lam(tau) with K_+(s) = n_beta(Omega) * conj(K(s)) (complex Lamb shift!).
    """
    z_rate = complex(alpha, omega_detune)
    kappa = gamma / z_rate  # exact integral int_0^infty K(s) ds
    Gamma = 2.0 * kappa.real
    Delta = kappa.imag
    n_b = 1.0 / (1.0 + math.exp(beta * Omega))
    Gamma_plus = Gamma * n_b

    # Exact matrix exponential for 2x2 ODE system in van Hove time
    A = np.array([[0.0, -1.0], [gamma / (lam * lam), -z_rate / (lam * lam)]], dtype=np.complex128)
    eigvals, V = np.linalg.eig(A)
    c0 = np.linalg.solve(V, np.array([1.0 + 0.0j, 0.0 + 0.0j]))

    taus = np.linspace(0.0, T, n_steps)
    v_lam = np.empty(n_steps, dtype=np.complex128)
    w_lam = np.empty(n_steps, dtype=np.complex128)
    for idx, tau in enumerate(taus):
        vec = V @ (c0 * np.exp(eigvals * tau))
        v_lam[idx] = vec[0]
        w_lam[idx] = vec[1]

    # Exact corrected Eq. (47): dz_lam/dtau = 2 Re[conj(v_lam) * n_b * w_lam]
    # since w_lam(tau) = int_0^{tau/lam^2} K(s) v_lam(tau - lam^2 s) ds and conj(K_+(s)) = n_b K(s)
    zdot_lam = 2.0 * np.real(np.conj(v_lam) * n_b * w_lam)
    dt = taus[1] - taus[0]
    z_lam = np.zeros(n_steps, dtype=np.float64)
    z_lam[1:] = np.cumsum(0.5 * (zdot_lam[:-1] + zdot_lam[1:]) * dt)

    v_D = np.exp(-kappa * taus)
    z_D = (Gamma_plus / Gamma) * (1.0 - np.exp(-Gamma * taus))

    # Moments M0, M1
    # |K(s)| = gamma e^{-alpha s}, |K_+(s)| = n_b gamma e^{-alpha s}
    M0 = (1.0 + n_b) * gamma / alpha
    M1 = (1.0 + n_b) * gamma / (alpha * alpha)

    err_v = np.abs(v_lam - v_D)
    err_z = np.abs(z_lam - z_D)
    cb_proxy = 5.0 * err_v + 2.0 * err_z
    bound_thm62 = 9.0 * (lam * lam) * M1 * (1.0 + M0 * taus) ** 2

    return {
        "taus": taus,
        "v_lam": v_lam,
        "v_D": v_D,
        "z_lam": z_lam,
        "z_D": z_D,
        "err_v": err_v,
        "err_z": err_z,
        "cb_proxy": cb_proxy,
        "bound_thm62": bound_thm62,
        "M0": M0,
        "M1": M1,
        "Gamma": Gamma,
        "Delta": Delta,
    }


def make_all_figures() -> dict:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    DATA_DIR.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 9.5,
            "axes.labelsize": 10,
            "axes.titlesize": 10.5,
            "legend.fontsize": 8.5,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )

    # ------------------------------------------------------------------
    # Figure 1: Soft-boundary crossover (Ex. 8.4) & Faithful-family saturation (Thm. 8.5)
    # ------------------------------------------------------------------
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), constrained_layout=True)

    ts = np.logspace(-9, -0.7, 500)
    eps_list = [0.0, 1e-8, 1e-6, 1e-4, 1e-2]
    colors1 = ["#111111", "#1f77b4", "#2ca02c", "#d95f02", "#7570b3"]
    plateau_rel_errs = {}
    for eps, col in zip(eps_list, colors1):
        p_t = 1.0 - (1.0 - eps) * np.exp(-ts)
        pi_t = (h2(p_t) - h2(eps)) / ts
        label = r"$\varepsilon = 0$ (rank-deficient)" if eps == 0.0 else rf"$\varepsilon = 10^{{{int(round(math.log10(eps)))}}}$"
        lw = 2.1 if eps == 0.0 else 1.5
        ax1.plot(ts, pi_t, label=label, color=col, linewidth=lw)
        if eps > 0.0:
            analytic = (1.0 - eps) * math.log((1.0 - eps) / eps)
            plateau_rel_errs[f"eps_{eps:.0e}"] = abs(float(pi_t[0]) - analytic) / analytic

    ax1.set_xscale("log")
    ax1.set_xlabel(r"Refresh time $t$")
    ax1.set_ylabel(r"Entropy restoration power $[S(\rho_t)-S(\rho_0)]/t$")
    ax1.set_title(r"(a) Soft-support logarithmic cutoff (Ex. 8.2)")
    ax1.set_ylim(0, 23.5)
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(frameon=False, loc="upper right")

    # Panel (b): Theorem 8.5 faithful-family saturation
    kp, km = 0.35, 0.65
    Lam = kp + km
    pi_eq = kp / Lam
    ts2 = np.logspace(-12, -1.5, 400)
    alphas = [0.25, 0.5, 1.0, 1.5, 2.0]
    colors2 = ["#7570b3", "#1f77b4", "#111111", "#2ca02c", "#d95f02"]
    sat_t12 = {}
    for alpha, col in zip(alphas, colors2):
        eps_t = ts2**alpha
        p_t = pi_eq + (eps_t - pi_eq) * np.exp(-Lam * ts2)
        P_t = (bin_kl(eps_t, pi_eq) - bin_kl(p_t, pi_eq)) / ts2
        norm_ratio = P_t / (kp * np.log(1.0 / ts2))
        ax2.plot(ts2, norm_ratio, color=col, linewidth=1.7, label=rf"$\alpha = {alpha:g}$ (limit ${min(alpha, 1.0):g}$)")
        ax2.axhline(min(alpha, 1.0), color=col, linestyle=":", linewidth=0.9, alpha=0.7)
        sat_t12[f"alpha_{alpha:g}"] = float(norm_ratio[0])

    ax2.set_xscale("log")
    ax2.set_xlabel(r"Refresh time $t$ (with $\varepsilon(t) = t^\alpha$)")
    ax2.set_ylabel(r"$P_{t^\alpha}(t) / [k_B T \kappa_+ \log(1/t)]$")
    ax2.set_title(r"(b) Faithful-family exponent saturation (Thm. 8.3)")
    ax2.set_ylim(0.15, 1.18)
    ax2.grid(True, which="major", alpha=0.25)
    ax2.legend(frameon=False, loc="lower left")

    fig1_path = FIG_DIR / "fig1_soft_boundary_and_saturation.pdf"
    fig.savefig(fig1_path, bbox_inches="tight")
    plt.close(fig)

    # ------------------------------------------------------------------
    # Figure 2: Explicit compact Dirac form factor (Def. 6.4) & Volterra/Zeno (Thm. 6.2, Prop. 6.10)
    # ------------------------------------------------------------------
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), constrained_layout=True)

    Omega = 1.0
    R = 0.5 / Omega
    omegas = np.logspace(-1.2, 1.0, 120)
    bhats = np.array([b_R_hat(float(w), R=R, n_quad=1200) for w in omegas])
    # Normalization constant N from L2 norm of g_R
    # ||g_R||^2 = (1/(2pi)^3) int 4 pi w^2 w^8 |b_hat(w)|^2 dw (for unit ||xi||=1)
    w_norm = np.linspace(0.0, 28.0, 4000)
    b_norm = np.array([b_R_hat(float(w), R=R, n_quad=600) for w in w_norm])
    norm_sq = float(np.trapezoid((w_norm**10) * (b_norm**2) / (2.0 * math.pi**2), w_norm))
    N_sq = 1.0 / norm_sq

    J_signed = (N_sq / (4.0 * math.pi**2)) * (omegas**10) * (bhats**2)
    J_pos_energy = 2.0 * J_signed  # exact 2x overcount under erroneous h_R

    bhat_Omega = b_R_hat(Omega, R=R, n_quad=2500)
    J_Omega = (N_sq / (4.0 * math.pi**2)) * (Omega**10) * (bhat_Omega**2)

    ax1.loglog(omegas, J_signed, color="#1f77b4", linewidth=2.0, label=r"Signed $D_R$: $J_{g_R}(\omega) = c_R \omega^{10} |\hat{b}_R(\omega)|^2$")
    ax1.loglog(omegas, J_pos_energy, color="#d62728", linestyle="--", linewidth=1.4, label=r"Erroneous $h_R$: $2 J_{g_R}(\omega)$ (overcounts $\Pi_-$)")
    ref_line = (J_signed[10] / (omegas[10] ** 10)) * (omegas[:45] ** 10)
    ax1.loglog(omegas[:45], ref_line, color="#555555", linestyle=":", linewidth=1.3, label=r"Threshold law $\propto \omega^{10}$")
    ax1.scatter([Omega], [J_Omega], color="#111111", zorder=5, s=36, label=rf"On-shell $\Omega=1$: $J_{{g_R}}(\Omega)={J_Omega:.3e} > 0$")
    ax1.set_xlabel(r"Frequency $\omega$ (units $\Omega = 1, R = 1/2$)")
    ax1.set_ylabel(r"Spectral density $J_{g_R}(\omega)$")
    ax1.set_title(r"(a) Compact Dirac datum $g_R$ (Def. 6.5, Lem. 6.6)")
    ax1.set_ylim(1e-18, 1e1)
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(frameon=False, loc="lower right", fontsize=7.8)

    # Panel (b): Complex-Lamb-shift Volterra error vs Theorem 6.2 bound + Zeno corner inset
    vol = solve_complex_volterra_ode(
        gamma=1.0, alpha=1.2, omega_detune=0.7, lam=0.05, beta=1.0, Omega=1.0, T=3.0, n_steps=1200
    )
    taus = vol["taus"]
    ax2.semilogy(taus[1:], vol["cb_proxy"][1:], color="#1f77b4", linewidth=2.0, label=r"Exact $5|v_\lambda-v_D| + 2|z_\lambda-z_D|$ ($\Delta \neq 0$)")
    ax2.semilogy(taus[1:], vol["bound_thm62"][1:], color="#d95f02", linestyle="--", linewidth=1.8, label=r"Theorem 6.3 bound $9\lambda^2 M_1 (1+M_0\tau)^2$")
    ax2.semilogy(taus[1:], vol["err_v"][1:], color="#2ca02c", linestyle="-.", linewidth=1.3, label=r"Amplitude defect $|v_\lambda(\tau)-v_D(\tau)|$")
    ax2.set_xlabel(r"Van Hove time $\tau = \lambda^2 t$ ($\lambda = 0.05$, $\Delta \neq 0$)")
    ax2.set_ylabel(r"Error / rigorous upper bound")
    ax2.set_title(r"(b) Finite-coupling Volterra error vs. Thm. 6.3")
    ax2.grid(True, which="major", alpha=0.25)
    ax2.legend(frameon=False, loc="lower right", fontsize=8.0)

    fig2_path = FIG_DIR / "fig2_dirac_kernel_and_volterra.pdf"
    fig.savefig(fig2_path, bbox_inches="tight")
    plt.close(fig)

    # Also check short-time Zeno t^2 slope on exact z_lam(lam^2 t)
    t_small = np.array([1e-4, 2e-4, 4e-4, 8e-4])
    lam_z = 0.2
    vol_zeno = solve_complex_volterra_ode(
        gamma=1.0, alpha=1.2, omega_detune=0.7, lam=lam_z, beta=1.0, Omega=1.0, T=lam_z * lam_z * 1e-2, n_steps=2000
    )
    taus_z = vol_zeno["taus"]
    phys_t = taus_z / (lam_z * lam_z)
    n_b_val = 1.0 / (1.0 + math.exp(1.0))
    # Leading quadratic coefficient: lam^2 * C_<(0) = lam^2 * n_b * gamma
    zeno_expected = (lam_z * lam_z) * n_b_val * 1.0
    zeno_ratio_at_t1 = float(vol_zeno["z_lam"][10] / (phys_t[10] ** 2)) / zeno_expected

    report = {
        "seed": 20261206,
        "soft_boundary_plateau_rel_errors_at_t_1e-9": plateau_rel_errs,
        "faithful_family_normalized_at_t_1e-12": sat_t12,
        "dirac_form_factor_Omega_1_R_0.5": {
            "bhat_Omega": bhat_Omega,
            "sinc_lower_bound": math.sin(0.5) / 0.5,
            "J_gR_Omega": J_Omega,
            "ratio_hR_to_DR": 2.0,
        },
        "complex_lamb_shift_volterra_check": {
            "lambda": 0.05,
            "Gamma": float(vol["Gamma"]),
            "Delta": float(vol["Delta"]),
            "M0": float(vol["M0"]),
            "M1": float(vol["M1"]),
            "max_cb_proxy_over_thm62_bound": float(np.max(vol["cb_proxy"][1:] / vol["bound_thm62"][1:])),
            "bound_holds_everywhere": bool(np.all(vol["cb_proxy"] <= vol["bound_thm62"] + 1e-15)),
        },
        "zeno_t2_ratio_to_analytic": zeno_ratio_at_t1,
    }
    (DATA_DIR / "diagnostic_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report


if __name__ == "__main__":
    rep = make_all_figures()
    print(json.dumps(rep, indent=2))
