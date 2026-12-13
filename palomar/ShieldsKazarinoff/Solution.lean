module

public import ShieldsKazarinoff

/-! # Proofs of the simplex distance inequalities -/

public section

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
  exact ShieldsKazarinoff.all_three_strengthened V hV P hP

/-- Every greater vertex-to-facet coefficient fails at a strictly interior point. -/
theorem tetrahedron_vertex_facet_sharpness (c : ℝ) (hc : 2 * Real.sqrt 2 < c) :
    ∃ (V : Fin 4 → EuclideanSpace ℝ (Fin 3)), AffineIndependent ℝ V ∧
      ∃ P ∈ interior (convexHull ℝ (Set.range V)),
        (∑ i, dist P (V i)) <
          c * ∑ i, Metric.infDist P (convexHull ℝ (V '' {j | j ≠ i})) := by
  exact ShieldsKazarinoff.sharpness_interior c hc

/-- The Shields inequalities for a Euclidean simplex of dimension at least three. -/
theorem simplex_shields (n : ℕ) (hn : 3 ≤ n)
    (V : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (hV : AffineIndependent ℝ V)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ convexHull ℝ (Set.range V)) :
    let D (m : ℕ) := ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m,
      Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin (n + 1)))))
    D 2 < ((n : ℝ) - 1) / 2 * (∑ i, dist P (V i)) ∧
      ((n : ℝ) + 1) / 2 * D n < D (n - 1) := by
  exact ShieldsKazarinoff.shields_simplex_both n hn V hV P hP

/-- The vertex-to-edge coefficient is optimal for strictly interior points. -/
theorem simplex_vertex_edge_sharpness (n : ℕ) (hn : 3 ≤ n)
    (c : ℝ) (hc : c < ((n : ℝ) - 1) / 2) :
    ∃ V : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ V ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior (convexHull ℝ (Set.range V)) ∧
      c * (∑ i, dist 0 (V i)) <
        ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2,
          Metric.infDist 0 (convexHull ℝ (V '' (S : Set (Fin (n + 1))))) := by
  exact ShieldsKazarinoff.shields_vertex_edge_sharpness_general n hn c hc

/-- A geometric median controls the sum of distances to every indexed face size. -/
theorem median_face_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (N : ℕ) (hN : 3 ≤ N) (m : ℕ) (hm : 2 ≤ m) (hmN : m < N)
    (V : Fin N → E) (P : E) (hP : ∀ Q : E, (∑ i, dist P (V i)) ≤ ∑ i, dist Q (V i)) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      Metric.infDist P (convexHull ℝ (V '' (S : Set (Fin N))))) ≤
      (Nat.choose N m : ℝ) / (N : ℝ) *
        Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1))) * (∑ i, dist P (V i)) := by
  simpa only [ShieldsKazarinoff.FiniteGeometry.faceDistanceSum,
    ShieldsKazarinoff.FiniteGeometry.faceDistance, ShieldsKazarinoff.FiniteGeometry.indexedFace,
    ShieldsKazarinoff.FiniteGeometry.radiusSum, ShieldsKazarinoff.Median.hierarchyCoefficient,
    Fintype.card_fin] using
      (ShieldsKazarinoff.Median.geometricMedian_faceDistanceSum_le V P hP
        (by simpa using hN) m hm (by simpa using hmN))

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
  simpa only [ShieldsKazarinoff.FiniteGeometry.faceDistanceSum,
    ShieldsKazarinoff.FiniteGeometry.faceDistance, ShieldsKazarinoff.FiniteGeometry.indexedFace,
    ShieldsKazarinoff.FiniteGeometry.radiusSum, ShieldsKazarinoff.Median.hierarchyCoefficient,
    ShieldsKazarinoff.Median.RegularGram, Fintype.card_fin] using
      (ShieldsKazarinoff.Median.geometricMedian_equality_iff_regular V P hP
        (by simpa using hN) m hm (by simpa using hmN) hR)

end ShieldsKazarinoffChallenge
