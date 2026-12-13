import ShieldsKazarinoff.Main
import ShieldsKazarinoff.ShieldsVertexSharpness
import ShieldsKazarinoff.ShieldsFacetBounds
import ShieldsKazarinoff.ShieldsFacetRefinement
import ShieldsKazarinoff.MedianSharpness
import ShieldsKazarinoff.CentroidEdges

/-!
# All three original tetrahedral distance inequalities

For a nondegenerate tetrahedron and any point of its closed convex hull,
`D0` sums the four vertex distances, `D1` sums the six closed-edge distances,
and `D2` sums the four closed-triangular-face distances.

This entry point combines the two Shields inequalities with the sharp
Kazarinoff theorem. Every declaration is an uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff
open FiniteGeometry

def D0 (V : Config) (P : E3) : ℝ := vertexSum V P
def D1 (V : Config) (P : E3) : ℝ := faceDistanceSum V P 2
def D2 (V : Config) (P : E3) : ℝ := closedFaceSum V P

/-- Both Shields statements, with the original strict coefficients. -/
theorem shields_both (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    D1 V P < D0 V P ∧ 2 * D2 V P < D1 V P := by
  refine ⟨shields_vertex_edge V hV P hP, ?_⟩
  have h := shields_edge_face_strict V hV P hP
  rwa [edgeDistanceSum_eq_faceDistanceSum] at h

/-- A single statement covering all three inequalities in Klee's K18. -/
theorem all_three_closed_inequalities (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (2 * Real.sqrt 2) * D2 V P < D0 V P ∧
      D1 V P < D0 V P ∧ 2 * D2 V P < D1 V P := by
  exact ⟨kazarinoff_closed_faces V hV P hP, shields_both V hV P hP⟩

/-- The same package with the uniform `2.03` edge–face improvement. -/
theorem all_three_strengthened (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (2 * Real.sqrt 2) * D2 V P < D0 V P ∧
      D1 V P < D0 V P ∧ (203 / 100 : ℝ) * D2 V P < D1 V P := by
  refine ⟨kazarinoff_closed_faces V hV P hP, shields_vertex_edge V hV P hP, ?_⟩
  have h := shields_edge_face_203 V hV P hP
  rwa [edgeDistanceSum_eq_faceDistanceSum] at h

/-- At a genuine geometric median the two upper bounds sharpen together. -/
theorem median_tetrahedral_bounds (V : Config) (P : E3)
    (hP : Median.IsGeometricMedian V P) :
    D1 V P ≤ Real.sqrt 3 / 2 * D0 V P ∧ D2 V P ≤ D0 V P / 3 := by
  refine ⟨Median.geometricMedian_four_edges V P hP, ?_⟩
  have h := Median.geometricMedian_four_faces V P hP
  have hf : faceDistanceSum V P 3 = closedFaceSum V P := by
    have hbridge := faceDistanceSum_codim_one V P (by decide : 0 < Fintype.card (Fin 4))
    simpa only [Fintype.card_fin, Nat.reduceSub, e3_facetDistanceSum] using hbridge
  simpa only [hf, e3_radiusSum, D0, D2] using h

end ShieldsKazarinoff
