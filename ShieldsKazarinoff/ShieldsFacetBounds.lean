module

public import ShieldsKazarinoff.ShieldsFacetGeometry
public import ShieldsKazarinoff.AngularStrict

/-!
# The tetrahedral edge-to-facet inequality

Each pair of closed facets contributes their common edge. The halfspace
and angular estimates give `2 D₂ < D₁` throughout a nondegenerate closed
tetrahedron.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace Facets
open FiniteGeometry

def ridge (V : Config) (i j : Fin 4) : Set E3 :=
  indexedFace V ({i, j} : Finset (Fin 4))ᶜ

def ridgeDistance (V : Config) (i j : Fin 4) : ℝ := Metric.infDist 0 (ridge V i j)

lemma ridge_symm (V : Config) (i j : Fin 4) : ridge V i j = ridge V j i := by
  simp only [ridge, Finset.pair_comm]

lemma ridgeDistance_symm (V : Config) (i j : Fin 4) :
    ridgeDistance V i j = ridgeDistance V j i := by rw [ridgeDistance, ridgeDistance, ridge_symm]

lemma ridge_nonempty (V : Config) (i j : Fin 4) : (ridge V i j).Nonempty := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 4)
  exact indexedFace_nonempty V ⟨k, by simp [hki, hkj]⟩

lemma ridge_subset_face (V : Config) (i j : Fin 4) : ridge V i j ⊆ closedFace V i := by
  rw [← e3_closedFacet]
  apply indexedFace_mono
  intro k hk
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  simp [hk'.1]

lemma ridge_inner_lower (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) {Y : E3} (hY : Y ∈ ridge V i j) :
    height V i ≤ ⟪normal V hV i, Y⟫ ∧ height V j ≤ ⟪normal V hV j, Y⟫ := by
  refine ⟨normal_face_lower V hV hP i (ridge_subset_face V i j hY), ?_⟩
  rw [ridge_symm] at hY
  exact normal_face_lower V hV hP j (ridge_subset_face V j i hY)

lemma cosine_pos (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) (hij : i ≠ j) :
    0 < Angular.cosine (normal V hV i) (normal V hV j) := by
  by_contra hh
  have hc : Angular.cosine (normal V hV i) (normal V hV j) = 0 :=
    le_antisymm (le_of_not_gt hh) (Angular.cosine_nonneg _ _)
  have hsum : normal V hV i + normal V hV j = 0 := by
    have hn := Angular.cosine_eq_half_norm _ _ (normal_unit V hV i) (normal_unit V hV j)
    rw [hc] at hn
    exact norm_eq_zero.mp (by linarith)
  obtain ⟨Y, hY⟩ := ridge_nonempty V i j
  obtain ⟨hiY, hjY⟩ := ridge_inner_lower V hV hP i j hY
  obtain ⟨hi, hj⟩ := Halfspace.zero_cosine_forces_zero_thresholds
    _ _ Y (normal_unit V hV i) (normal_unit V hV j)
    _ _ (height_nonneg V i) (height_nonneg V j) hiY hjY hc
  have hneg := zero_height_inner_opposite V hV hP i hi
  have hzero := zero_height_inner_vertex V hV hP j i hj hij
  have hinner := congrArg (fun z : E3 => ⟪z, V i⟫) hsum
  rw [inner_add_left, inner_zero_left, hzero] at hinner
  linarith

lemma ridge_pair_bound (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) :
    height V i + height V j - Angular.cosine (normal V hV i) (normal V hV j) *
      Real.sqrt (height V i) * Real.sqrt (height V j) ≤ ridgeDistance V i j := by
  exact Halfspace.infDist_ge_pair_bound (ridge V i j) (ridge_nonempty V i j)
    _ _ (normal_unit V hV i) (normal_unit V hV j) _ _
    (height_nonneg V i) (height_nonneg V j)
    (fun Y hY => (ridge_inner_lower V hV hP i j hY).1)
    (fun Y hY => (ridge_inner_lower V hV hP i j hY).2)

lemma ridge_reciprocal_bound (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) (hij : i ≠ j) :
    height V i + height V j - 2 * Real.sqrt (height V i) * Real.sqrt (height V j) +
      Real.sqrt (height V i) * Real.sqrt (height V j) /
        Angular.cosine (normal V hV i) (normal V hV j) ≤ ridgeDistance V i j := by
  exact Halfspace.infDist_ge_reciprocal_bound (ridge V i j) (ridge_nonempty V i j)
    _ _ (normal_unit V hV i) (normal_unit V hV j) _ _
    (height_nonneg V i) (height_nonneg V j)
    (fun Y hY => (ridge_inner_lower V hV hP i j hY).1)
    (fun Y hY => (ridge_inner_lower V hV hP i j hY).2)
    (cosine_pos V hV hP i j hij)

lemma ridgeDistance_lower (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) :
    height V i ≤ ridgeDistance V i j ∧ height V j ≤ ridgeDistance V i j ∧
      height V i + height V j ≤
        2 * Angular.cosine (normal V hV i) (normal V hV j) * ridgeDistance V i j := by
  obtain ⟨Y, hY, hmin⟩ := (indexedFace_compact V _).exists_infDist_eq_dist
    (ridge_nonempty V i j) 0
  rw [dist_zero_left] at hmin
  obtain ⟨hi, hj⟩ := ridge_inner_lower V hV hP i j hY
  have hh := Halfspace.thresholds_le_norm _ _ Y (normal_unit V hV i) (normal_unit V hV j)
    _ _ hi hj
  simpa only [← hmin, ridgeDistance, ridge] using hh

lemma ridge_sum_eq_edge_sum (V : Config) : pairSum (ridgeDistance V) = edgeDistanceSum V 0 := by
  change pairSum (fun i j => faceDistance V 0 ({i, j} : Finset (Fin 4))ᶜ) = _
  have h := pairSum_complementary_faces V (0 : E3) (by norm_num : 2 ≤ Fintype.card (Fin 4))
  norm_num only [Fintype.card_fin] at h
  rw [edgeDistanceSum_eq_faceDistanceSum]
  exact h

lemma sum_height_eq (V : Config) : (∑ i, height V i) = closedFaceSum V 0 := by
  simp only [height_eq, closedFaceSum]

lemma sum_height_pos (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V) :
    0 < ∑ i, height V i := by
  obtain ⟨i, hi⟩ := exists_positive_height V hV hP
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => height_nonneg V j)).mpr ⟨i, mem_univ i, hi⟩

lemma ridge_sum_lower (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V) :
    3 * (∑ i, height V i) - Angular.energy (normal V hV) (fun i => Real.sqrt (height V i)) ≤
      edgeDistanceSum V 0 := by
  have h := pairSum_mono (fun i j _ => ridge_pair_bound V hV hP i j)
  rw [ridge_sum_eq_edge_sum] at h
  have halg : pairSum (fun i j => height V i + height V j -
        Angular.cosine (normal V hV i) (normal V hV j) *
          Real.sqrt (height V i) * Real.sqrt (height V j)) =
      3 * (∑ i, height V i) - Angular.energy (normal V hV) (fun i => Real.sqrt (height V i)) := by
    change pairSum _ = 3 * (∑ i, height V i) - pairSum _
    rw [pairSum_fin_four _ (fun i j => by rw [Angular.cosine_symm]; ring),
      pairSum_fin_four _ (fun i j => by rw [Angular.cosine_symm]; ring), Fin.sum_univ_four]
    ring
  rwa [halg] at h

lemma nondegenerate_translate (V : Config) (hV : Nondegenerate V) (P : E3) :
    Nondegenerate (translate V P) := by
  apply (nondegenerate_iff _).mpr
  intro w hs hv
  have hv' : (∑ i, w i • V i) = 0 := by
    simp only [FiniteGeometry.translate, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hs, zero_smul, sub_zero] at hv
    exact hv
  exact (nondegenerate_iff V).mp hV w hs hv'

theorem edge_face_strict_zero (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) : 2 * closedFaceSum V 0 < edgeDistanceSum V 0 := by
  have hp : ∃ i, 0 < Real.sqrt (height V i) := by
    obtain ⟨i, hi⟩ := exists_positive_height V hV hP
    exact ⟨i, Real.sqrt_pos.mpr hi⟩
  have he := Angular.tetra_energy_lt (normal V hV) (normal_unit V hV)
    (normal_enclosing V hV hP) (fun i => Real.sqrt (height V i))
    (fun i => Real.sqrt_nonneg _) (normal_pairwise_distinct V hV hP) hp
  simp_rw [Real.sq_sqrt (height_nonneg V _)] at he
  have hl := ridge_sum_lower V hV hP
  rw [sum_height_eq] at he hl
  linarith

end Facets

theorem closedFaceSum_pos (V : Config) (hV : Nondegenerate V) (P : E3) (hP : P ∈ carrier V) :
    0 < closedFaceSum V P := by
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := Facets.sum_height_pos W hW h0
  rw [Facets.sum_height_eq, ← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum] at h
  exact h

/-- The third Shields inequality uses distances to closed edges and closed
faces and holds for every point in the closed nondegenerate tetrahedron. -/
theorem shields_edge_face_strict (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    2 * closedFaceSum V P < FiniteGeometry.edgeDistanceSum V P := by
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := Facets.edge_face_strict_zero W hW h0
  rw [← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.edgeDistanceSum_translate] at h
  exact h

end ShieldsKazarinoff
