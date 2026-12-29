# Changelog

All notable releases and verification milestones for `Vvynot/oml-sheffer-21-refutations`.
Git commit timestamps, GitHub publication timestamps, RFC 3161 timestamps, and third-party archive records are maintained separately and never backdated.

## [1.0.0] - 2026-12-29
- Initial public release containing:
  - Pure-kernel Lean 4 proofs (`lean/MathProof/OMLSheffer21.lean`, 517 lines) refuting 3-variable length-21 OML Sheffer-stroke candidates `#1`, `#2`, and `#4` and proving well-founded / acyclic finite OMWAL completeness.
  - Exhaustive Python verifier (`scripts/verify.py`), candidate list (`scripts/58-survivors`), verified countermodel JSON, and 23 archived Twee 2.6.1 equational proof logs (`certificates/twee_proofs/`).
  - Standardized documentation suite (`README.md`, `RESULTS.md`, `PRIOR_ART.md`, `VERIFICATION.md`, `REPRODUCIBILITY.md`, `AUTHORS.md`, `CITATION.cff`, `LICENSE`, `SHA256SUMS`), clean-room verification logs, and GitHub Actions CI workflow.
