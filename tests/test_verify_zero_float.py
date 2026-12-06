"""Pytest suite for AST-audited zero-float verification of ARR-2026-6EVZ1F28PK8YDR6X v2."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_audit() -> None:
    violations = vzf.audit_zero_float_ast(ROOT / "python" / "verify_zero_float.py")
    assert violations == [], f"Found floating-point usage: {violations}"


def test_cuntz_two_sector_qms() -> None:
    res = vzf.verify_cuntz_two_sector_qms()
    assert all(res.values())


def test_graded_car_spectator_and_klein() -> None:
    res = vzf.verify_graded_car_spectator_and_klein()
    assert all(res.values())


def test_signed_dirac_and_lamb_shift_volterra() -> None:
    res = vzf.verify_signed_dirac_and_lamb_shift_volterra()
    assert all(res.values())


def test_causal_scattering_factorization() -> None:
    res = vzf.verify_causal_scattering_factorization()
    assert all(res.values())


def test_soft_boundary_and_cb_bounds() -> None:
    res = vzf.verify_soft_boundary_and_cb_bounds()
    assert all(res.values())
