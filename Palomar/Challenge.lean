module

public import Mathlib

/-!
# Distance inequalities for closed simplex faces

A face spanned by a subset of the vertex indices is the convex hull of those
vertices. Distances are metric distances to these closed sets. An observation
point can lie anywhere in the closed simplex, including its boundary.

The tetrahedral inequalities compare vertex, edge, and triangular-face
distance sums. The sharpness statement for the vertex-to-face inequality
allows the observation point to be strictly interior. The edge-to-facet
statements give a uniform improvement over `9/4`, rule out every coefficient
above `5/2` at strictly interior points, and identify `5/2` as the optimum
on edges and vertices. In higher dimensions
the Shields inequalities compare vertices with edges and codimension-two
faces with facets. The median estimates concern arbitrary indexed point
families and use a point minimizing the total vertex distance.
-/

public section

open scoped Classical
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoffChallenge

/-- Klee K18 for closed tetrahedra, with the coefficient 203/100 for edge to facet. -/
theorem tetrahedron_inequalities
    (V : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hV : AffineIndependent ℝ V)
    (P : EuclideanSpace ℝ (Fin 3)) (hP : P ∈ convexHull ℝ (Set.range V)) :
    let D₀ := ∑ i, dist P (V i)
    let D₁ := ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin 4))))
    let D₂ := ∑ i, Metric.infDist P (convexHull ℝ (V '' {j | j ≠ i}))
    (2 * Real.sqrt 2) * D₂ < D₀ ∧ D₁ < D₀ ∧ (203 / 100 : ℝ) * D₂ < D₁ := by
  sorry

/-- Every greater vertex-to-facet coefficient fails at a strictly interior point. -/
theorem tetrahedron_vertex_facet_sharpness (c : ℝ) (hc : 2 * Real.sqrt 2 < c) :
    ∃ (V : Fin 4 → EuclideanSpace ℝ (Fin 3)), AffineIndependent ℝ V ∧
      ∃ P ∈ interior (convexHull ℝ (Set.range V)),
        (∑ i, dist P (V i)) <
          c * ∑ i, Metric.infDist P (convexHull ℝ (V '' {j | j ≠ i})) := by
  sorry

/-- A uniform positive improvement on the coefficient 9/4 for closed tetrahedral faces. -/
theorem tetrahedron_edge_facet_uniform_gap :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ∀ (V : Fin 4 → EuclideanSpace ℝ (Fin 3)), AffineIndependent ℝ V →
        ∀ P ∈ convexHull ℝ (Set.range V),
          (9 / 4 + ε) * (∑ i, Metric.infDist P (convexHull ℝ (V '' {j | j ≠ i}))) <
            ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
              Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin 4)))) := by
  sorry

/-- Every edge-to-facet coefficient above 5/2 fails at a strictly interior point. -/
theorem tetrahedron_edge_facet_interior_obstruction (c : ℝ) (hc : (5 / 2 : ℝ) < c) :
    ∃ (V : Fin 4 → EuclideanSpace ℝ (Fin 3)), AffineIndependent ℝ V ∧
      ∃ P ∈ interior (convexHull ℝ (Set.range V)),
        (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
          Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin 4))))) <
            c * ∑ i, Metric.infDist P (convexHull ℝ (V '' {j | j ≠ i})) := by
  sorry

/-- The optimum on edges and vertices, described by at most two positive facet distances. -/
theorem tetrahedron_edge_facet_edge_supported_optimum (c : ℝ) :
    (∀ (V : Fin 4 → EuclideanSpace ℝ (Fin 3)), AffineIndependent ℝ V →
      ∀ P ∈ convexHull ℝ (Set.range V),
        let d := fun i => Metric.infDist P (convexHull ℝ (V '' {j | j ≠ i}))
        ((Finset.univ : Finset (Fin 4)).filter (fun i => 0 < d i)).card ≤ 2 →
          c * (∑ i, d i) ≤ ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
            Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin 4))))) ↔ c ≤ 5 / 2 := by
  sorry

/-- The Shields inequalities for a Euclidean simplex of dimension at least three. -/
theorem simplex_shields (n : ℕ) (hn : 3 ≤ n)
    (V : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (hV : AffineIndependent ℝ V)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ convexHull ℝ (Set.range V)) :
    let D (m : ℕ) := ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m,
      Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin (n + 1)))))
    D 2 < ((n : ℝ) - 1) / 2 * (∑ i, dist P (V i)) ∧
      ((n : ℝ) + 1) / 2 * D n < D (n - 1) := by
  sorry

/-- The vertex-to-edge coefficient is optimal for strictly interior points. -/
theorem simplex_vertex_edge_sharpness (n : ℕ) (hn : 3 ≤ n)
    (c : ℝ) (hc : c < ((n : ℝ) - 1) / 2) :
    ∃ V : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ V ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior (convexHull ℝ (Set.range V)) ∧
      c * (∑ i, dist 0 (V i)) <
        ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2,
          Metric.infDist 0 (convexHull ℝ (V '' (S : Set (Fin (n + 1))))) := by
  sorry

/-- A geometric median controls the sum of distances to every indexed face size. -/
theorem median_face_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ) (hN : 3 ≤ N) (m : ℕ) (hm : 2 ≤ m) (hmN : m < N)
    (V : Fin N → E) (P : E) (hP : ∀ Q : E, (∑ i, dist P (V i)) ≤ ∑ i, dist Q (V i)) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin N))))) ≤
      (Nat.choose N m : ℝ) / (N : ℝ) *
        Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1))) * (∑ i, dist P (V i)) := by
  sorry

/-- Positive-radius equality characterizes the centered regular-simplex Gram matrix. -/
theorem median_face_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ) (hN : 3 ≤ N) (m : ℕ) (hm : 2 ≤ m) (hmN : m < N)
    (V : Fin N → E) (P : E) (hP : ∀ Q : E, (∑ i, dist P (V i)) ≤ ∑ i, dist Q (V i))
    (hR : 0 < ∑ i, dist P (V i)) :
    let R := ∑ i, dist P (V i)
    let r := R / (N : ℝ)
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin N))))) =
      (Nat.choose N m : ℝ) / (N : ℝ) *
        Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1))) * R ↔
      ∀ i j, ⟪V i - P, V j - P⟫ = if i = j then r ^ 2 else -(r ^ 2) / ((N : ℝ) - 1) := by
  sorry

end ShieldsKazarinoffChallenge
