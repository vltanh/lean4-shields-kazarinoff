import ShieldsKazarinoff.NineQuartersGeometry

/-!
# A five-halves certificate from one nearly antipodal normal pair

If two actual nearest-facet normals have inner product at most `-23/25`,
six explicit pair certificates prove the coefficient `5/2` for all four
nonnegative heights. The remaining four cross pairs use endpoint bounds;
the opposite pair uses their average. No balancing or stationarity
assumption is needed for the scalar assembly.

This is an uncompiled source draft for a geometric subcase. It does not
assert the unrestricted five-halves target.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

namespace NearAntipodal
open FiniteGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma half_angle_le_fifth (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hangle : ⟪u, v⟫_ℝ ≤ -(23 / 25 : ℝ)) :
    Angular.cosine u v ≤ (1 / 5 : ℝ) := by
  have hs := Angular.cosine_sq u v hu hv
  have hc := Angular.cosine_nonneg u v
  nlinarith

/-- The six explicit pair allocations have row sum exactly `5/2`.
The first pair has coefficients `(5/2,5/2)`, the opposite pair has
`(1/2,1/2)`, and the four cross pairs point towards indices two and three. -/
lemma four_pair_certificate (h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hsymm : ∀ i j, q i j = q j i)
    (h01 : (5 / 2 : ℝ) * (h 0 + h 1) ≤ q 0 1)
    (h02 : h 2 ≤ q 0 2) (h03 : h 3 ≤ q 0 3)
    (h12 : h 2 ≤ q 1 2) (h13 : h 3 ≤ q 1 3)
    (h23 : h 2 + h 3 ≤ 2 * q 2 3) :
    (5 / 2 : ℝ) * (∑ i, h i) ≤ pairSum q := by
  rw [Fin.sum_univ_four, pairSum_fin_four q hsymm]
  linarith

end NearAntipodal

namespace Facets
open FiniteGeometry

/-- The normal-pair certificate applies to actual closed edges and actual
closed triangular facets. A permutation chooses the distinguished pair. -/
theorem edge_face_five_halves_near_antipodal_zero
    (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V)
    (σ : Equiv.Perm (Fin 4))
    (hangle : ⟪normal V hV (σ 0), normal V hV (σ 1)⟫_ℝ ≤ -(23 / 25 : ℝ)) :
    (5 / 2 : ℝ) * closedFaceSum V 0 ≤ edgeDistanceSum V 0 := by
  let h : Fin 4 → ℝ := fun i => height V (σ i)
  let q : Fin 4 → Fin 4 → ℝ := fun i j => ridgeDistance V (σ i) (σ j)
  have hsymm : ∀ i j, q i j = q j i := by
    intro i j
    exact ridgeDistance_symm V (σ i) (σ j)
  have hc : Angular.cosine (normal V hV (σ 0)) (normal V hV (σ 1)) ≤
      (1 / 5 : ℝ) :=
    NearAntipodal.half_angle_le_fifth _ _
      (normal_unit V hV (σ 0)) (normal_unit V hV (σ 1)) hangle
  have hq : 0 ≤ ridgeDistance V (σ 0) (σ 1) := Metric.infDist_nonneg
  have hl01 := (ridgeDistance_lower V hV hP (σ 0) (σ 1)).2.2
  have h01 : (5 / 2 : ℝ) * (h 0 + h 1) ≤ q 0 1 := by
    have hm := mul_le_mul_of_nonneg_right hc hq
    dsimp [h, q]
    nlinarith [hm]
  have h02 : h 2 ≤ q 0 2 := (ridgeDistance_lower V hV hP (σ 0) (σ 2)).2.1
  have h03 : h 3 ≤ q 0 3 := (ridgeDistance_lower V hV hP (σ 0) (σ 3)).2.1
  have h12 : h 2 ≤ q 1 2 := (ridgeDistance_lower V hV hP (σ 1) (σ 2)).2.1
  have h13 : h 3 ≤ q 1 3 := (ridgeDistance_lower V hV hP (σ 1) (σ 3)).2.1
  have h23 : h 2 + h 3 ≤ 2 * q 2 3 := by
    have hl := ridgeDistance_lower V hV hP (σ 2) (σ 3)
    dsimp [h, q]
    linarith [hl.1, hl.2.1]
  have hcert := NearAntipodal.four_pair_certificate h q hsymm
    h01 h02 h03 h12 h13 h23
  have hsum : (∑ i, h i) = ∑ i, height V i := Equiv.sum_comp σ (height V)
  have hpairs : pairSum q = pairSum (ridgeDistance V) :=
    NineQuarters.pairSum_permute (ridgeDistance V) σ
  rw [hsum, hpairs, sum_height_eq, ridge_sum_eq_edge_sum] at hcert
  exact hcert

end Facets

/-- The translated geometric form includes all observation points in the
closed tetrahedron that satisfy the stated near-antipodal normal condition. -/
theorem shields_edge_face_five_halves_near_antipodal
    (V : Config) (hV : Nondegenerate V) (P : E3) (hP : P ∈ carrier V)
    (σ : Equiv.Perm (Fin 4))
    (hangle : ⟪Facets.normal (FiniteGeometry.translate V P)
        (Facets.nondegenerate_translate V hV P) (σ 0),
      Facets.normal (FiniteGeometry.translate V P)
        (Facets.nondegenerate_translate V hV P) (σ 1)⟫_ℝ ≤ -(23 / 25 : ℝ)) :
    (5 / 2 : ℝ) * closedFaceSum V P ≤ FiniteGeometry.edgeDistanceSum V P := by
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := Facets.edge_face_five_halves_near_antipodal_zero W hW h0 σ hangle
  rw [← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.edgeDistanceSum_translate] at h
  exact h

end ShieldsKazarinoff
