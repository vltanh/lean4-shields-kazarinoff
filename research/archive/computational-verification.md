# Computational verification record

Previous-session record, not a fresh run in this PR:
- Facet-boundary certificate: 961 leaves, reported independently checked; certificate SHA-256 fb4b8d7efd699a5dc026dd26d7aa23cc3a1b5ac15a53b3291e57409229499c24. The raw JSON, checker and analytic sharp-neighborhood proof were not uploaded before the prior environment disconnected. This is a reproducibility blocker.
- Clark verifier: reported fresh replay passed 79/80 initial regions after adding explicit interval guards for fixed-vector norms. The last region was interrupted with 1,400,000 examined boxes, zero failures, nonempty stack; author's reference total 1,712,529. Do not count the region as passed. Neither raw replay logs nor patched code were recovered for this PR.
- Original source hash reported by Clark: 5bf6d62333e61633422d96e696983fb0ccf0e098efb882cc99876f9b1a39f780. Previous-session hardened source hash: 32227fb944db0c6d63916baaeda6849cfdca312c8490a942fa5be4bb2ef859d1.
- Last region arguments (five lower/upper pairs, then width and cap): 0.25 0.375 0.4330127019 0.8660254038 0 0.5 0 0.8660254038 0 0.4330127019 1e-4 2000000000. Check both FAIL 0 and unfinished stack 0, and compare exact archived output. Exit code and volume percentage alone are not enough.
- No Lean formalization or compilation in this PR. No claim of external review.
