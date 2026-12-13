import ShieldsKazarinoff.NineQuartersPointwise
import ShieldsKazarinoff.NineQuartersCompact

/-!
# The strict interval for the optimal unrestricted edge–face coefficient

The public theorems in this file discharge the pointwise premise of the
compactness theorem.  Their only geometric inputs are a nondegenerate
tetrahedron and a point of its closed convex hull.  Distances are to actual
closed edges and actual closed triangular facets.

The conclusion is `9/4 < optimalCoefficient ≤ 5/2`.  The positive uniform
gap is existential; no numerical size for it and no exact value of the
optimum are asserted.  The unrestricted `5/2` lower target remains open.

Complete uncompiled source draft.  No Lean compilation, elaboration,
build, or kernel check has been performed.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.OptimalEdgeFace

/-- There is one coefficient strictly above nine quarters that works for
all nondegenerate tetrahedra and every point of their closed hulls.
All normal-configuration premises are discharged by the pointwise theorem. -/
theorem exists_uniform_coefficient_gt_nine_quarters :
    ∃ c : ℝ, (9 / 4 : ℝ) < c ∧ c ≤ 5 / 2 ∧ UniversalBound c := by
  apply NineQuartersCompact.exists_uniform_coefficient
  intro u a h q hu ha hs hb hh hhpos hq hqsymm hfeas
  exact NineQuarters.pairSum_gt_nine_quarters u a h q
    hu ha hs hb hh hhpos hq hqsymm hfeas

/-- A uniform positive gap, with an explicit upper bound on its size.
The gap itself is not evaluated numerically. -/
theorem exists_positive_uniform_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ UniversalBound (9 / 4 + δ) := by
  obtain ⟨c, hc, hcupper, hbound⟩ := exists_uniform_coefficient_gt_nine_quarters
  refine ⟨c - 9 / 4, by linarith, by linarith, ?_⟩
  have heq : (9 / 4 : ℝ) + (c - 9 / 4) = c := by ring
  rw [heq]
  exact hbound

/-- Compactness, rather than pointwise strictness alone, puts the actual
optimal universal coefficient strictly above nine quarters. -/
theorem optimalCoefficient_lower_strict : (9 / 4 : ℝ) < optimalCoefficient := by
  obtain ⟨c, hc, _, hbound⟩ := exists_uniform_coefficient_gt_nine_quarters
  exact hc.trans_le ((universalBound_iff_le_optimal c).mp hbound)

/-- The full strict bracket for the coefficient defined from actual
closed-edge and closed-facet inequalities. -/
theorem optimalCoefficient_strict_interval :
    (9 / 4 : ℝ) < optimalCoefficient ∧ optimalCoefficient ≤ (5 / 2 : ℝ) :=
  ⟨optimalCoefficient_lower_strict, optimalCoefficient_upper⟩

/-- The same admissible interval describes coefficients on the strictly
interior observation domain. -/
theorem exists_interior_coefficient_gt_nine_quarters :
    ∃ c : ℝ, (9 / 4 : ℝ) < c ∧ c ≤ 5 / 2 ∧ InteriorBound c := by
  obtain ⟨c, hc, hcupper, hbound⟩ := exists_uniform_coefficient_gt_nine_quarters
  exact ⟨c, hc, hcupper, (universalBound_iff_interiorBound c).mp hbound⟩

end ShieldsKazarinoff.OptimalEdgeFace

namespace ShieldsKazarinoff

/-- In particular every individual tetrahedron satisfies the strict
nine-quarters bound, including boundary observation points. -/
theorem shields_edge_face_strict_nine_quarters
    (V : Config) (hV : Nondegenerate V) (P : E3) (hP : P ∈ carrier V) :
    (9 / 4 : ℝ) * closedFaceSum V P < FiniteGeometry.edgeDistanceSum V P := by
  have hH := closedFaceSum_pos V hV P hP
  exact (mul_lt_mul_of_pos_right OptimalEdgeFace.optimalCoefficient_lower_strict hH).trans_le
    (OptimalEdgeFace.optimalCoefficient_admissible V hV P hP)

/-- A smaller positive gap gives a strict inequality uniformly over every
tetrahedron and observation point.  No lower-bound conjecture is an input. -/
theorem shields_edge_face_exists_strict_uniform_gap :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
        (9 / 4 + ε) * closedFaceSum V P < FiniteGeometry.edgeDistanceSum V P := by
  obtain ⟨δ, hδ, hδupper, hbound⟩ := OptimalEdgeFace.exists_positive_uniform_gap
  refine ⟨δ / 2, by positivity, by linarith, ?_⟩
  intro V hV P hP
  have hH := closedFaceSum_pos V hV P hP
  have hcoef : (9 / 4 : ℝ) + δ / 2 < 9 / 4 + δ := by linarith
  exact (mul_lt_mul_of_pos_right hcoef hH).trans_le (hbound V hV P hP)

end ShieldsKazarinoff
