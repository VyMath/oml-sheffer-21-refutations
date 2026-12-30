# Changelog

All notable releases and verification milestones for `VyMath/oml-sheffer-21-refutations` (originally published under `Vvynot/oml-sheffer-21-refutations`).
Git commit timestamps, GitHub publication timestamps, RFC 3161 timestamps, and third-party archive records are maintained separately and never backdated.

## [1.1.0] - 2026-12-30
- Ported all Lean files to Lean 4 `module` syntax and added Palomar-compatible `lean/Challenge.lean` (178 lines, Mathlib-only imports), `lean/Solution.lean`, `lean/comparator.json`, `lean/formalization.yaml` (`agent-reviewed`), `docs/THEOREM_EXPLAINER_EN.md`, and `.github/workflows/palomar-preflight.yml`.
- Updated `AUTHORS.md`, `formalization.yaml`, `.zenodo.json`, and `verify.yml` to build `MathProof Challenge Solution` and transparently disclose AI-agent proof discovery/formalization/auditing under human project organization and maintenance (`Haotian Wang`), with no human mathematician peer review.

## [1.0.1] - 2026-12-30
- Transferred repository from `Vvynot/oml-sheffer-21-refutations` to `VyMath/oml-sheffer-21-refutations` (GitHub permanently redirects the original URL; full commit and `v1.0.0` release history preserved unchanged).
- Added `.zenodo.json` (`upload_type: "software"`, MIT license, full provenance and AI-role disclosure) and updated `CITATION.cff` / `REPRODUCIBILITY.md` to canonical `VyMath` URLs for permanent Zenodo DOI archival.
- Regenerated `SHA256SUMS`. No changes to Lean 4 proofs (`OMLSheffer21.lean`) or verification scripts.

## [1.0.0] - 2026-12-29
- Initial public release containing:
  - Pure-kernel Lean 4 proofs (`lean/MathProof/OMLSheffer21.lean`, 517 lines) refuting 3-variable length-21 OML Sheffer-stroke candidates `#1`, `#2`, and `#4` and proving well-founded / acyclic finite OMWAL completeness.
  - Exhaustive Python verifier (`scripts/verify.py`), candidate list (`scripts/58-survivors`), verified countermodel JSON, and 23 archived Twee 2.6.1 equational proof logs (`certificates/twee_proofs/`).
  - Standardized documentation suite (`README.md`, `RESULTS.md`, `PRIOR_ART.md`, `VERIFICATION.md`, `REPRODUCIBILITY.md`, `AUTHORS.md`, `CITATION.cff`, `LICENSE`, `SHA256SUMS`), clean-room verification logs, and GitHub Actions CI workflow.
