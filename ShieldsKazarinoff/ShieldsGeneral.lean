import ShieldsKazarinoff.ShieldsVertexGeneralSharpness
import ShieldsKazarinoff.ShieldsFacetGeneralBoundary
import ShieldsKazarinoff.MedianEqualityDimension

/-!
# Higher-dimensional Shields and the median equality classification

The public entry point for the new general theorems. Face sums are indexed
by their number of vertices: `2` means edges, `n` means facets of an
`n`-simplex, and `n-1` means its codimension-two faces.

Every result remains an uncompiled source draft.
-/

noncomputable section
open Set
open scoped BigOperators

namespace ShieldsKazarinoff
open FiniteGeometry

/-- Both Shields inequalities for every Euclidean `n`-simplex, `n ≥ 3`,
and every observation point in its closed convex hull. -/
theorem shields_simplex_both (n : ℕ) (hn : 3 ≤ n)
    (V : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (hV : AffineIndependent ℝ V) (P : EuclideanSpace ℝ (Fin n))
    (hP : Encloses V P) :
    faceDistanceSum V P 2 < ((n : ℝ) - 1) / 2 * radiusSum V P ∧
      ((n : ℝ) + 1) / 2 * faceDistanceSum V P n <
        faceDistanceSum V P (n - 1) :=
  ⟨shields_simplex_vertex_edge n hn V hV P hP,
    shields_codimension_two_euclidean hn V hV P hP⟩

/-- A simplex attains the median hierarchy at one nontrivial level exactly
when its centered Gram matrix is regular. -/
theorem simplex_median_equality_iff_regular (n : ℕ) (hn : 2 ≤ n)
    (V : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : Median.IsGeometricMedian V P)
    (hR : 0 < radiusSum V P) (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    faceDistanceSum V P m = Median.hierarchyCoefficient (n + 1) m * radiusSum V P ↔
      Median.RegularGram V P (radiusSum V P / ((n : ℝ) + 1)) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    Median.geometricMedian_equality_iff_regular V P hP (by simpa using (show 3 ≤ n + 1 by omega))
      m hm (by simpa using (show m < n + 1 by omega)) hR

end ShieldsKazarinoff
