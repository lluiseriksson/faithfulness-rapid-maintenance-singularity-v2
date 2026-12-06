# Faithfulness, Not Algebra Type, Controls the Rapid-Maintenance Singularity (v2)

Companion formal verification, zero-float symbolic audit, and vector figure repository for:

> **Lluis Eriksson**, *Faithfulness, Not Algebra Type, Controls the Rapid-Maintenance Singularity: Graded-CAR Dirac Realizations, Exact Covariant Scattering, Faithful-Family Saturation, and Formal Verification*, Version 2 (6 December 2026, release `v1.0.1`).  
> Canonical AIRR record: [https://airr.science/papers/ARR-2026-6EVZ1F28PK8YDR6X/](https://airr.science/papers/ARR-2026-6EVZ1F28PK8YDR6X/)

## Repository Layout

- `lean/FaithfulnessMaintenance.lean` & `lean/AuditAxioms.lean` — Standalone zero-Mathlib **Lean 4.36.0** formalization (**36 audited declarations**, zero `sorry`, zero warnings, zero `native_decide`, zero custom axioms).
- `python/verify_zero_float.py` & `tests/test_verify_zero_float.py` — **AST-audited zero-float exact SymPy** verification suite (6/6 `pytest -W error` tests, zero floating-point literals or calls).
- `python/make_figures.py` — Separated numerical diagnostic and vector PDF figure generator (`seed = 20261206`) producing `figures/fig1_soft_boundary_and_saturation.pdf`, `figures/fig2_dirac_kernel_and_volterra.pdf`, and `data/diagnostic_report.json`.
- `paper.tex`, `references.bib`, `paper.pdf` — Complete v2 manuscript source and stamped canonical PDF.

## Reproducing All Checks

```bash
# 1. Standalone Lean 4.36.0 build and axiom audit
cd lean
lean -DwarningAsError=true -o FaithfulnessMaintenance.olean FaithfulnessMaintenance.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST-audited zero-float exact SymPy test suite
pytest -W error -v tests/test_verify_zero_float.py

# 3. Separated diagnostic report and vector PDF figures
python3 python/make_figures.py
```

## Licensing

- Manuscript (`paper.tex`, `paper.pdf`, `references.bib`): **CC-BY-4.0**
- Code (`lean/`, `python/`, `tests/`): **MIT** (`LICENSES/MIT.txt`)
- Diagnostic data (`data/`): **CC0-1.0**
