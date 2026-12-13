# Verification

## Lean

Run the checks from the repository root. The [toolchain](../lean-toolchain)
and [Lake manifest](../lake-manifest.json) pin Lean and Mathlib to the
`v4.37.0-rc2` release.

| Command | Check |
| --- | --- |
| `lake exe cache get` | Fetch the pinned Mathlib build cache. |
| `lake build` | Compile the library and Palomar modules. |
| `lake env lean scripts/Audit.lean` | Check all declarations in the library and Solution for axiom dependencies. |
| `lake env lake comparator --config=Palomar/comparator.json` | Compare the Challenge and Solution and replay the proofs with Lean and NanoDa. |

The audit and Comparator permit `propext`, `Classical.choice`, and
`Quot.sound`. The Mathlib-only [Challenge](../Palomar/Challenge.lean)
uses `sorry` for the comparison targets. The
[Solution](../Palomar/Solution.lean) supplies proof terms from the library.

## Palomar

| Field | Value |
| --- | --- |
| Project root | `.` |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Formalization metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Statement module | `Palomar.Challenge` |
| Proof module | `Palomar.Solution` |

The hosted preflight checks a public commit. [Preflight workflow](../.github/workflows/palomar-preflight.yml) · [Palomar verification guide](https://submit.palomar-registry.org/llms.txt)
