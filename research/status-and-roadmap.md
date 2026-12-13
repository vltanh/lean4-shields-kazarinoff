# Simplex distance research questions

The [result inventory](../FORMALIZATION_STATUS.md) lists the inequalities,
their statements in Lean, and the research arguments. [Prior work](../docs/ShieldsKazarinoff/PRIOR_WORK.md)
covers Klee K18, the planar and supporting-plane results, and earlier
higher-dimensional work.

| Question | Mathematical starting point |
|---|---|
| Optimal unrestricted edge-to-face coefficient | The global tetrahedral lower bound is `203/100`. The edge family gives an upper bound of `5/2` on the unrestricted optimum. The reciprocal halfspace formulation specifies a candidate inequality. [Edge-to-facet estimates](edge_facet_refinements.md) |
| Sharp vertex-to-facet constants in dimensions above three | The sharp edge theorem gives an upper bound for the unrestricted coefficient. [Vertex-to-facet inequality on edges](edge_vertex_facet.md) |
| Optimal unrestricted ridge-to-facet coefficient | The strict simplex bound is `(n+1)/2`. Boundary formulas compare the coefficient with the size of the positive barycentric support. [Higher-dimensional proof map](higher_dimensional_formalization.md) |
| Extension of the analytic tetrahedral proof | The minimum-enclosing-ball construction gives the supporting-plane dual vectors in dimension three. The support-graph argument constrains closed-face maximizers. [Unrestricted hand proof](unrestricted_hand_proof.md) |

The [computational verification record](archive/computational-verification.md)
and [archived attack note](archive/closed_face_unrestricted_attack.md)
describe the interval-based approach.
