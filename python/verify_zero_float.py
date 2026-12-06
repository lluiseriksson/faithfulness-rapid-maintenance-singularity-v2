"""AST-audited zero-float exact symbolic verifier for:
  Lluis Eriksson,
  "Faithfulness, Not Algebra Type, Controls the Rapid-Maintenance Singularity" (v2),
  ARR-2026-6EVZ1F28PK8YDR6X.

STRICT ZERO-FLOAT POLICY:
  This module contains NO floating-point literals, NO calls to float(),
  and NO numpy/scipy imports. Every verification runs over exact integers,
  rationals (sympy.Rational), and symbolic rings (sympy.Symbol / sympy.Matrix).
"""

from __future__ import annotations

import ast
from pathlib import Path
import sympy as sp


def audit_zero_float_ast(filepath: Path) -> list[str]:
    """Parse Python source AST and return any floating-point violations."""
    source = filepath.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(filepath))
    violations: list[str] = []
    banned_imports = {"numpy", "scipy", "mpmath", "math"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                violations.append(f"line {node.lineno}: call to float()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {
                "evalf",
                "N",
            }:
                violations.append(f"line {node.lineno}: numerical eval call .{node.func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    violations.append(f"line {node.lineno}: banned float import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned_imports:
                violations.append(f"line {node.lineno}: banned float import from {node.module}")
    return violations


def _kron(*mats: sp.Matrix) -> sp.Matrix:
    out = mats[0]
    for m in mats[1:]:
        out = sp.kronecker_product(out, m)
    return out


def verify_cuntz_two_sector_qms() -> dict[str, bool]:
    """Theorem 3.1: exact 2-sector QMS, invariance of eta_r, binary orbit, and commutant fixing."""
    kp, km, t = sp.symbols("kp km t", positive=True)
    lam = kp + km
    r = km / lam
    one_minus_r = kp / lam

    P = sp.Matrix([[1, 0], [0, 0]])
    Q = sp.Matrix([[0, 0], [0, 1]])
    V = sp.Matrix([[0, 0], [1, 0]])
    Vs = V.T

    assert P + Q == sp.eye(2)
    assert V * V == sp.zeros(2)
    assert Vs * V == P
    assert V * Vs == Q

    def L_heis(X: sp.Matrix) -> sp.Matrix:
        return kp * (Vs * X * V - sp.Rational(1, 2) * (P * X + X * P)) + km * (
            V * X * Vs - sp.Rational(1, 2) * (Q * X + X * Q)
        )

    def L_predual(rho: sp.Matrix) -> sp.Matrix:
        return kp * (V * rho * Vs - sp.Rational(1, 2) * (P * rho + rho * P)) + km * (
            Vs * rho * V - sp.Rational(1, 2) * (Q * rho + rho * Q)
        )

    phi0 = P
    phi1 = Q
    eta_r = r * phi0 + one_minus_r * phi1

    assert sp.simplify(L_heis(sp.eye(2))) == sp.zeros(2)
    assert sp.simplify(L_predual(phi0) - kp * (phi1 - phi0)) == sp.zeros(2)
    assert sp.simplify(L_predual(phi1) - km * (phi0 - phi1)) == sp.zeros(2)
    assert sp.simplify(L_predual(eta_r)) == sp.zeros(2)

    p_t = one_minus_r * (1 - sp.exp(-lam * t))
    phi_t = (1 - p_t) * phi0 + p_t * phi1
    assert sp.simplify(sp.diff(phi_t, t) - L_predual(phi_t)) == sp.zeros(2)
    assert sp.simplify(sp.diff(p_t, t).subs(t, 0) - kp) == 0

    return {
        "cuntz_relations": True,
        "eta_r_invariant": True,
        "exact_orbit_and_leakage": True,
    }


def verify_graded_car_spectator_and_klein() -> dict[str, bool]:
    """Resolution of Material Error 1 (Secs. 5-6): exact 3-mode CAR algebra (8x8 matrices).

    Modes:
      a : system mode in N_a
      c : orthogonal local CAR mode in graded commutant R_a^{gr}
      B : bath CAR mode in F_R
    Checks:
      1. [c, V] = 0 where V = a* B + B* a (graded spectator commutes with V!).
      2. {r, V} = 0 where r = (P - Q) c in ungraded commutant R_a (refutes v1!).
      3. Untwisted L_D(c) = -2 (gp P + gm Q) c != 0, whereas parity-twisted L_D^{gr}(c) = 0!
      4. L_D^{gr}(X) = L_D(X) on every even observable X in A(O).
      5. Klein unitary U_K = P x I + Q x Gamma_c intertwines Phi (x_gr) id with Phi x id.
    """
    I2 = sp.eye(2)
    sz = sp.Matrix([[1, 0], [0, -1]])
    sm = sp.Matrix([[0, 1], [0, 0]])  # annihilation |1> -> |0>
    sp_op = sm.T

    # 3-mode Jordan-Wigner on C^2 (mode a) x C^2 (mode c) x C^2 (mode B)
    a3 = _kron(sm, I2, I2)
    as3 = a3.T
    c3 = _kron(sz, sm, I2)
    cs3 = c3.T
    B3 = _kron(sz, sz, sm)
    Bs3 = B3.T

    P3 = a3 * as3
    Q3 = as3 * a3
    Za3 = P3 - Q3
    r3 = Za3 * c3  # in ungraded commutant R_a = N_a' \cap F(O)
    V3 = as3 * B3 + Bs3 * a3

    # Canonical anticommutation relations
    assert a3 * as3 + as3 * a3 == sp.eye(8)
    assert c3 * cs3 + cs3 * c3 == sp.eye(8)
    assert B3 * Bs3 + Bs3 * B3 == sp.eye(8)
    assert a3 * c3 + c3 * a3 == sp.zeros(8)
    assert a3 * B3 + B3 * a3 == sp.zeros(8)
    assert c3 * B3 + B3 * c3 == sp.zeros(8)

    # Core structural dichotomy between R_a^{gr} and R_a:
    assert c3 * V3 - V3 * c3 == sp.zeros(8)  # [c, V] = 0!
    assert r3 * a3 - a3 * r3 == sp.zeros(8)  # r in R_a
    assert r3 * as3 - as3 * r3 == sp.zeros(8)
    assert r3 * V3 + V3 * r3 == sp.zeros(8)  # {r, V} = 0 (anticommutes with V!)
    assert r3 * V3 - V3 * r3 != sp.zeros(8)

    # 2-mode system algebra F(O) = N_a (x_gr) R_a^{gr} (4x4 matrices)
    a = _kron(sm, I2)
    as_ = a.T
    c = _kron(sz, sm)
    P = a * as_
    Q = as_ * a
    GammaF = _kron(sz, sz)
    assert GammaF * GammaF == sp.eye(4)

    gp, gm, Delta = sp.symbols("gp gm Delta", real=True)

    def theta(X: sp.Matrix) -> sp.Matrix:
        return GammaF * X * GammaF

    def L_untwisted(X: sp.Matrix) -> sp.Matrix:
        return (
            sp.I * Delta * (Q * X - X * Q)
            + gp * (a * X * as_ - sp.Rational(1, 2) * (P * X + X * P))
            + gm * (as_ * X * a - sp.Rational(1, 2) * (Q * X + X * Q))
        )

    def L_graded(X: sp.Matrix) -> sp.Matrix:
        return (
            sp.I * Delta * (Q * X - X * Q)
            + gp * (a * theta(X) * as_ - sp.Rational(1, 2) * (P * X + X * P))
            + gm * (as_ * theta(X) * a - sp.Rational(1, 2) * (Q * X + X * Q))
        )

    # Exact refutation of untwisted L_D on c vs exact fixing by L_D^{gr}:
    assert sp.simplify(L_untwisted(c) - (-2 * (gp * P + gm * Q) * c)) == sp.zeros(4)
    assert sp.simplify(L_graded(c)) == sp.zeros(4)
    assert sp.simplify(L_graded(c.T)) == sp.zeros(4)
    assert sp.simplify(L_graded(c.T * c)) == sp.zeros(4)

    # On arbitrary even element X (8 free parameters), L_graded(X) == L_untwisted(X)
    even_basis = [
        _kron(I2, I2),
        _kron(sz, I2),
        _kron(I2, sz),
        _kron(sz, sz),
        a * c,
        a * c.T,
        as_ * c,
        as_ * c.T,
    ]
    for B_even in even_basis:
        assert theta(B_even) == B_even
        assert sp.simplify(L_graded(B_even) - L_untwisted(B_even)) == sp.zeros(4)

    # Exact Klein unitary intertwining U_K = P x I2 + Q x sz:
    # For any parity-preserving gauge-covariant map Phi on M2 with parameters (v, z),
    # U_K (Phi (x_gr) id)(X) U_K = (Phi x id)(U_K X U_K) on ALL 16 basis elements of M4!
    v, vc, z = sp.symbols("v vc z")
    w = v * vc
    P2 = sp.Matrix([[1, 0], [0, 0]])
    Q2 = sp.Matrix([[0, 0], [0, 1]])
    UK = _kron(P2, I2) + _kron(Q2, sz)
    assert UK * UK == sp.eye(4)

    def Phi_N(u: sp.Matrix) -> sp.Matrix:
        # u = u00 P + u11 Q + u01 a + u10 a*
        u00, u01, u10, u11 = u[0, 0], u[0, 1], u[1, 0], u[1, 1]
        # Phi(P) = (1-z) P + (1-z-w) Q, Phi(Q) = z P + (w+z) Q, Phi(a) = v a, Phi(a*) = vc a*
        out00 = u00 * (1 - z) + u11 * z
        out11 = u00 * (1 - z - w) + u11 * (w + z)
        return sp.Matrix([[out00, v * u01], [vc * u10, out11]])

    # Basis of N_a (2x2) and R_a^{gr} (represented via pi_2(y0 + y1) = I2 x y0 + sz x y1)
    N_basis = [
        (sp.Matrix([[1, 0], [0, 0]]), 0),
        (sp.Matrix([[0, 0], [0, 1]]), 0),
        (sm, 1),
        (sp_op, 1),
    ]
    R_basis = [
        (sp.Matrix([[1, 0], [0, 0]]), 0),
        (sp.Matrix([[0, 0], [0, 1]]), 0),
        (sm, 1),
        (sp_op, 1),
    ]

    for u_mat, _ in N_basis:
        for y_mat, y_par in R_basis:
            pi_uy = _kron(u_mat, I2) * (_kron(I2, y_mat) if y_par == 0 else _kron(sz, y_mat))
            pi_Phi_uy = _kron(Phi_N(u_mat), I2) * (
                _kron(I2, y_mat) if y_par == 0 else _kron(sz, y_mat)
            )
            lhs = UK * pi_Phi_uy * UK
            # Apply (Phi_N x id_2) to X = UK * pi_uy * UK
            X = UK * pi_uy * UK
            rhs = sp.zeros(4)
            for r_idx in range(2):
                for c_idx in range(2):
                    # Extract 2x2 block in first tensor slot for each (r_idx, c_idx) of second slot
                    sub = sp.Matrix(
                        [
                            [X[0 * 2 + r_idx, 0 * 2 + c_idx], X[0 * 2 + r_idx, 1 * 2 + c_idx]],
                            [X[1 * 2 + r_idx, 0 * 2 + c_idx], X[1 * 2 + r_idx, 1 * 2 + c_idx]],
                        ]
                    )
                    psub = Phi_N(sub)
                    for i0 in range(2):
                        for j0 in range(2):
                            rhs[i0 * 2 + r_idx, j0 * 2 + c_idx] = psub[i0, j0]
            assert sp.simplify(lhs - rhs) == sp.zeros(4)

    return {
        "graded_spectator_commutes_with_V": True,
        "ungraded_commutant_anticommutes_with_V": True,
        "graded_LD_fixes_R_gr_and_matches_even": True,
        "klein_unitary_intertwining_all_16_basis": True,
    }


def verify_signed_dirac_and_lamb_shift_volterra() -> dict[str, bool]:
    """Resolution of Material Error 2 (Sec. 6) and complex-Lamb-shift conjugate in Eq. (47)."""
    px, py, pz, m = sp.symbols("px py pz m", real=True)
    Ep = sp.sqrt(px**2 + py**2 + pz**2 + m**2)

    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz = sp.Matrix([[1, 0], [0, -1]])
    I2 = sp.eye(2)
    Z2 = sp.zeros(2)

    alpha_x = sp.BlockMatrix([[Z2, sx], [sx, Z2]]).as_explicit()
    alpha_y = sp.BlockMatrix([[Z2, sy], [sy, Z2]]).as_explicit()
    alpha_z = sp.BlockMatrix([[Z2, sz], [sz, Z2]]).as_explicit()
    beta_D = sp.BlockMatrix([[I2, Z2], [Z2, -I2]]).as_explicit()

    D_p = px * alpha_x + py * alpha_y + pz * alpha_z + m * beta_D
    assert sp.simplify(D_p * D_p - (px**2 + py**2 + pz**2 + m**2) * sp.eye(4)) == sp.zeros(4)

    Pi_plus = sp.Rational(1, 2) * (sp.eye(4) + D_p / Ep)
    Pi_minus = sp.Rational(1, 2) * (sp.eye(4) - D_p / Ep)
    assert sp.simplify(Pi_plus + Pi_minus - sp.eye(4)) == sp.zeros(4)
    assert sp.simplify(Pi_plus * Pi_plus - Pi_plus) == sp.zeros(4)
    assert sp.simplify(Pi_minus * Pi_minus - Pi_minus) == sp.zeros(4)
    assert sp.simplify(Pi_plus * Pi_minus) == sp.zeros(4)
    assert sp.simplify(Ep * Pi_plus - Ep * Pi_minus - D_p) == sp.zeros(4)

    # Angular average for massless m=0: Pi_+(sigma) + Pi_+(-sigma) = I_4, so
    # int_{S^2} Pi_+(sigma) dsigma = (1/2) * 4 pi * I_4 = 2 pi I_4,
    # and <xi, Pi_+(sigma) xi> + <xi, Pi_+(-sigma) xi> = ||xi||^2 (exact 50/50 split -> factor of 2!)
    D0_p = px * alpha_x + py * alpha_y + pz * alpha_z
    Pi0_plus = sp.Rational(1, 2) * (sp.eye(4) + D0_p / sp.sqrt(px**2 + py**2 + pz**2))
    Pi0_plus_neg = Pi0_plus.subs({px: -px, py: -py, pz: -pz})
    assert sp.simplify(Pi0_plus + Pi0_plus_neg - sp.eye(4)) == sp.zeros(4)

    # Complex Lamb-shift check in Eq. (47):
    Gamma, Delta, gp, kp_im, tau = sp.symbols("Gamma Delta gp kp_im tau", real=True)
    kappa = sp.Rational(1, 2) * Gamma + sp.I * Delta
    kappa_plus = sp.Rational(1, 2) * gp + sp.I * kp_im
    v_D = sp.exp(-kappa * tau)
    v_D_bar = sp.exp(-sp.conjugate(kappa) * tau)

    # Corrected Eq. (47): 2 Re[v_D(tau) * kappa_plus * conj(v_D(tau))] = gp * exp(-Gamma * tau)
    zdot_corrected = sp.simplify(
        v_D * kappa_plus * v_D_bar + sp.conjugate(v_D * kappa_plus * v_D_bar)
    )
    assert sp.simplify(zdot_corrected - gp * sp.exp(-Gamma * tau)) == 0

    # Unconjugated v1 Eq. (47): 2 Re[v_D(tau)^2 * kappa_plus] fails whenever Delta != 0!
    zdot_v1 = sp.simplify(v_D * kappa_plus * v_D + sp.conjugate(v_D * kappa_plus * v_D))
    assert sp.simplify(zdot_v1 - gp * sp.exp(-Gamma * tau)) != 0

    return {
        "signed_dirac_projector_algebra": True,
        "antipodal_50_50_split_factor_two": True,
        "lamb_shift_conjugate_cancellation": True,
    }


def verify_causal_scattering_factorization() -> dict[str, bool]:
    """Resolution of Material Error 3 (Thm 7.1(v)): exact 4x4 discrete causal chain.

    Discrete causal chain with 4 spacetime points t_0 < t_1 < t_2 < t_3:
      retarded G^+_0 strictly lower-triangular (propagates forward in time),
      advanced G^-_0 strictly upper-triangular (propagates backward in time),
      K_2 supported at t_1 (earlier), K_1 supported at t_2 (later).
    Verifies NONPERTURBATIVELY (as exact rational functions of lambda):
      - r^pm = (1 + lam G^pm_0 R)^{-1} = 1 - lam G^pm_lam R
      - s^{fwd} = (r^-)^{-1} r^+ satisfies s^{fwd}_{1+2} = s^{fwd}_1 * s^{fwd}_2
      - s^{bwd} = (r^+)^{-1} r^- satisfies s^{bwd}_{1+2} = s^{bwd}_2 * s^{bwd}_1
      - s^{fwd}_1 * s^{fwd}_2 != s^{fwd}_2 * s^{fwd}_1 (noncommuting couplings!)
    """
    lam, k1, k2 = sp.symbols("lam k1 k2")
    I4 = sp.eye(4)

    # Strictly causal free Green operators on 4-step chain:
    # (G^+_0)_{i,j} = 1 if i > j else 0; (G^-_0)_{i,j} = 1 if i < j else 0
    Gp0 = sp.Matrix([[1 if i > j else 0 for j in range(4)] for i in range(4)])
    Gm0 = sp.Matrix([[1 if i < j else 0 for j in range(4)] for i in range(4)])

    # K_2 earlier (index 1), K_1 later (index 2)
    R2 = sp.zeros(4)
    R2[1, 1] = k2
    R1 = sp.zeros(4)
    R1[2, 2] = k1
    R12 = R1 + R2

    # Verify causal support orthogonality:
    assert R2 * Gp0 * R1 == sp.zeros(4)
    assert R1 * Gm0 * R2 == sp.zeros(4)

    def moller_and_scattering(R: sp.Matrix):
        # Exact resolvent G^pm_lam = (I + lam G^pm_0 R)^{-1} G^pm_0
        Gp_lam = (I4 + lam * Gp0 * R).inv() * Gp0
        Gm_lam = (I4 + lam * Gm0 * R).inv() * Gm0
        # Verify resolvent identities
        assert sp.simplify(Gp_lam - Gp0 + lam * Gp0 * R * Gp_lam) == sp.zeros(4)
        assert sp.simplify(Gm_lam - Gm0 + lam * Gm0 * R * Gm_lam) == sp.zeros(4)
        rp = I4 - lam * Gp_lam * R
        rm = I4 - lam * Gm_lam * R
        rp_inv = I4 + lam * Gp0 * R
        rm_inv = I4 + lam * Gm0 * R
        assert sp.simplify(rp_inv * rp - I4) == sp.zeros(4)
        assert sp.simplify(rm_inv * rm - I4) == sp.zeros(4)
        s_fwd = sp.simplify(rm_inv * rp)
        s_bwd = sp.simplify(rp_inv * rm)
        assert sp.simplify(s_fwd * s_bwd - I4) == sp.zeros(4)
        return s_fwd, s_bwd

    s_fwd_1, s_bwd_1 = moller_and_scattering(R1)
    s_fwd_2, s_bwd_2 = moller_and_scattering(R2)
    s_fwd_12, s_bwd_12 = moller_and_scattering(R12)

    # Exact nonperturbative causal factorization in BOTH conventions:
    assert sp.simplify(s_fwd_12 - s_fwd_1 * s_fwd_2) == sp.zeros(4)
    assert sp.simplify(s_bwd_12 - s_bwd_2 * s_bwd_1) == sp.zeros(4)
    # Confirm noncommutativity (proving v1's reversed order on s_bwd was genuinely false!)
    assert sp.simplify(s_bwd_12 - s_bwd_1 * s_bwd_2) != sp.zeros(4)

    return {
        "resolvent_and_moller_inverses": True,
        "forward_factorization_s1_s2": True,
        "backward_factorization_s2_s1": True,
        "refutes_v1_reversed_order": True,
    }


def verify_soft_boundary_and_cb_bounds() -> dict[str, bool]:
    """Theorem 8.1 exact soft-boundary entropy-slope identity and Thms 6.2/7.5 cb bounds."""
    eps = sp.symbols("eps", positive=True)
    # 4-level block-diagonal softened state rho_eps = (1-eps) rho + eps tau
    p1, p2 = sp.Rational(3, 5), sp.Rational(2, 5)
    q1, q2 = sp.Rational(1, 4), sp.Rational(3, 4)
    rho = sp.diag(p1, p2, 0, 0)
    tau = sp.diag(0, 0, q1, q2)
    P = sp.diag(1, 1, 0, 0)
    Q = sp.diag(0, 0, 1, 1)
    rho_eps = (1 - eps) * rho + eps * tau

    # General traceless Hermitian perturbation X = L(rho_eps)
    x00, x11, x22, x01, x02, x13, x23 = sp.symbols("x00 x11 x22 x01 x02 x13 x23", real=True)
    x33 = -(x00 + x11 + x22)
    X = sp.Matrix(
        [
            [x00, x01, x02, 0],
            [x01, x11, 0, x13],
            [x02, 0, x22, x23],
            [0, x13, x23, x33],
        ]
    )
    assert sp.trace(X) == 0

    log_rho_eps = sp.diag(
        sp.log((1 - eps) * p1),
        sp.log((1 - eps) * p2),
        sp.log(eps * q1),
        sp.log(eps * q2),
    )
    log_rho_P = sp.diag(sp.log(p1), sp.log(p2), 0, 0)
    log_tau_Q = sp.diag(0, 0, sp.log(q1), sp.log(q2))

    b_eps = sp.trace(Q * X)
    lhs = -sp.trace(X * log_rho_eps)
    rhs = (
        b_eps * sp.log((1 - eps) / eps)
        - sp.trace(P * X * P * log_rho_P)
        - sp.trace(Q * X * Q * log_tau_Q)
    )
    assert sp.simplify(sp.expand_log(lhs - rhs, force=True)) == 0

    # Exact polynomial envelopes for Thms 6.2 & 7.5
    x = sp.symbols("x", nonnegative=True)
    slack_davies = sp.expand(9 * (1 + x) ** 2 - (5 * (1 + x) + 4 * (1 + x) * (1 + 2 * x)))
    assert slack_davies == x + x**2
    slack_feshbach = sp.expand(9 * (1 + x) - (5 + 4 * (1 + 2 * x)))
    assert slack_feshbach == x

    return {
        "soft_boundary_trace_identity": True,
        "davies_and_feshbach_envelopes": True,
    }


def run_all_verifications() -> dict[str, dict[str, bool]]:
    violations = audit_zero_float_ast(Path(__file__))
    if violations:
        raise AssertionError(f"Zero-float AST audit failed: {violations}")
    return {
        "ast_audit": {"zero_float_clean": True},
        "theorem_3_1_cuntz": verify_cuntz_two_sector_qms(),
        "material_error_1_graded_car": verify_graded_car_spectator_and_klein(),
        "material_error_2_signed_dirac": verify_signed_dirac_and_lamb_shift_volterra(),
        "material_error_3_causal_scattering": verify_causal_scattering_factorization(),
        "theorems_6_2_7_5_8_1": verify_soft_boundary_and_cb_bounds(),
    }


if __name__ == "__main__":
    results = run_all_verifications()
    for section, checks in results.items():
        print(f"[PASS] {section}: {checks}")
