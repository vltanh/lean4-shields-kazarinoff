# Simplex distance research questions

The [result inventory](../results.md) lists the inequalities,
their statements in Lean, and the research arguments. [Prior work](../prior-work.md)
covers Klee K18, the planar and supporting-plane results, and earlier
higher-dimensional work.

| Question | Mathematical starting point |
|---|---|
| Optimal unrestricted edge-to-face coefficient | The optimal coefficient lies in `(9/4, 5/2]`. The halfspace formulation gives a sufficient condition for the lower bound at `5/2`. [Optimal edge-to-facet coefficient](optimal_edge_face_target.md) |
| Sharp vertex-to-facet constants in dimensions above three | The sharp edge theorem gives an upper bound for the unrestricted coefficient. [Vertex-to-facet inequality on edges](edge_vertex_facet.md) |
| Optimal unrestricted ridge-to-facet coefficient | The strict simplex bound is `(n+1)/2`. Boundary formulas compare the coefficient with the size of the positive barycentric support. [Higher-dimensional proof map](higher_dimensional_formalization.md) |
| Extension of the analytic tetrahedral proof | The minimum-enclosing-ball construction gives the supporting-plane dual vectors in dimension three. The support-graph argument constrains closed-face maximizers. [Unrestricted hand proof](../paper/main.pdf) |

The [computational verification record](archive/computational-verification.md)
and [archived attack note](archive/closed_face_unrestricted_attack.md)
describe the interval-based approach.
