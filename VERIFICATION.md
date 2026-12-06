# Verification Report — ARR-2026-6EVZ1F28PK8YDR6X (v2)

- **Lean 4.36.0 standalone formalization (`lean/FaithfulnessMaintenance.lean`, `lean/AuditAxioms.lean`):**
  - Compiled with `lean -DwarningAsError=true` (zero external imports, zero Mathlib).
  - **36 audited declarations**, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms` (only `{}` or `[propext, Quot.sound]`).
- **AST-audited zero-float exact SymPy suite (`python/verify_zero_float.py`, `tests/test_verify_zero_float.py`):**
  - `pytest -W error`: **6/6 PASSED**.
  - Automated AST check confirms zero float literals, zero `float()` calls, and zero numerical library imports.
- **Separated diagnostic & figure suite (`python/make_figures.py`, `data/diagnostic_report.json`):**
  - Deterministic (`seed = 20261206`); generates both vector PDF figures (`figures/fig1_soft_boundary_and_saturation.pdf`, `figures/fig2_dirac_kernel_and_volterra.pdf`).
- **Citation & Archive Integrity:**
  - All own-programme citations resolve to canonical `https://airr.science/papers/<ARR_ID>/` URLs with zero legacy archive identifiers anywhere in the bundle or extracted PDF text.
  - Companion repository: `https://github.com/lluiseriksson/faithfulness-rapid-maintenance-singularity-v2` (tag `v1.0.1`, GitHub Actions CI green).
