module

public import ShieldsKazarinoff.ShieldsFacetGeneral

/-!
# A boundary refinement in every dimension

For an `N`-vertex simplex, let `m` count the positive closed-facet
distances. The closed ridge sum is strictly greater than `N-(m+1)/2`
times the facet sum. A point in the relative interior of an `m`-vertex
face has precisely those `m` positive barycentric coordinates. The
vertex case uses uniqueness of nearest points. The case `m ≥ 2` uses
distinct projection normals.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Indices of facets at positive distance from the reference point. -/
def positiveFacetIndices (V : Fin N → E) (P : E) : Finset (Fin N) :=
  univ.filter (fun i => 0 < faceDistance V P (univ.erase i))

@[simp] lemma mem_positiveFacetIndices (V : Fin N → E) (P : E) (i : Fin N) :
    i ∈ positiveFacetIndices V P ↔ 0 < faceDistance V P (univ.erase i) := by
  simp [positiveFacetIndices]

lemma positiveFacetIndices_translate (V : Fin N → E) (P : E) :
    positiveFacetIndices (translate V P) 0 = positiveFacetIndices V P := by
  simp only [positiveFacetIndices, faceDistance_translate]

end FiniteGeometry

namespace SimplexGeneral
open FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma mem_positiveFacetIndices_iff_coord_pos (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (P : E) (hP : Encloses V P) (i : Fin N) :
    i ∈ positiveFacetIndices V P ↔ 0 < coord V hV hd i P := by
  rw [mem_positiveFacetIndices]
  have hz := facetDistance_zero_iff_coord_zero V hV hd hN P hP i
  constructor
  · intro hi
    by_contra hc
    have hc0 : coord V hV hd i P = 0 :=
      le_antisymm (le_of_not_gt hc) (coord_nonneg_at V hV hd P hP i)
    exact (ne_of_gt hi) (hz.mpr hc0)
  · intro hi
    by_contra hc
    have hc0 : faceDistance V P (univ.erase i) = 0 :=
      le_antisymm (le_of_not_gt hc) (faceDistance_nonneg V P _)
    exact (ne_of_gt hi) (hz.mp hc0)

lemma positiveFacetIndices_eq_coord_support (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (P : E) (hP : Encloses V P) :
    positiveFacetIndices V P = univ.filter (fun i => 0 < coord V hV hd i P) := by
  ext i
  rw [mem_positiveFacetIndices_iff_coord_pos V hV hd hN P hP i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma height_zero_of_not_active (V : Fin N → E) {i : Fin N}
    (hi : i ∉ positiveFacetIndices V 0) : height V i = 0 := by
  have hnot : ¬0 < height V i :=
    fun h => hi ((mem_positiveFacetIndices V 0 i).mpr h)
  exact le_antisymm (le_of_not_gt hnot) (height_nonneg V i)

lemma sum_height_active (V : Fin N → E) :
    (∑ i ∈ positiveFacetIndices V 0, height V i) = ∑ i, height V i := by
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => height_zero_of_not_active V hi)

lemma positiveFacetIndices_nonempty (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (hP : Encloses V 0) :
    (positiveFacetIndices V 0).Nonempty := by
  obtain ⟨i, hi⟩ := exists_positive_height V hV hd hN hP
  exact ⟨i, (mem_positiveFacetIndices V 0 i).mpr hi⟩

private lemma pairSum_eq_on_of_zero (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ)
    (hrow : ∀ i, i ∉ S → ∀ j, f i j = 0)
    (hcol : ∀ j, j ∉ S → ∀ i, f i j = 0) : pairSum f = pairSumOn S f := by
  have hi (i : Fin N) :
      (∑ j ∈ S, if i ≠ j then f i j else 0) =
        ∑ j, if i ≠ j then f i j else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [hcol j hj i, ite_self]
  have ho :
      (∑ i ∈ S, ∑ j, if i ≠ j then f i j else 0) =
        ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [hrow i hi, ite_self, Finset.sum_const_zero]
  unfold pairSum pairSumOn
  simp_rw [hi]
  rw [ho]

lemma energy_eq_active (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) :
    Angular.energy (normal V hV hd hN) (fun i => Real.sqrt (height V i)) =
      pairSumOn (positiveFacetIndices V 0) (fun i j =>
        Real.sqrt (height V i) * Real.sqrt (height V j) *
          Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j)) := by
  apply pairSum_eq_on_of_zero
  · intro i hi j
    simp only [height_zero_of_not_active V hi, Real.sqrt_zero, zero_mul]
  · intro j hj i
    simp only [height_zero_of_not_active V hj, Real.sqrt_zero, mul_zero, zero_mul]

/-- A strict pair average bounds the angular energy when at least two
facet distances are positive. -/
lemma active_energy_lt (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (hP : Encloses V 0)
    (hactive : 2 ≤ (positiveFacetIndices V 0).card) :
    Angular.energy (normal V hV hd hN) (fun i => Real.sqrt (height V i)) <
      (((positiveFacetIndices V 0).card : ℝ) - 1) / 2 * ∑ i, height V i := by
  let S := positiveFacetIndices V 0
  have hpair (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) (hij : i ≠ j) :
      Real.sqrt (height V i) * Real.sqrt (height V j) *
        Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) <
          (height V i + height V j) / 2 := by
    have hip : 0 < height V i := (mem_positiveFacetIndices V 0 i).mp hi
    have hjp : 0 < height V j := (mem_positiveFacetIndices V 0 j).mp hj
    have hc := Angular.cosine_lt_one _ _ (normal_unit V hV hd hN i)
      (normal_unit V hV hd hN j) (normal_pairwise_distinct V hV hd hN hP hij)
    have hp : 0 < Real.sqrt (height V i) * Real.sqrt (height V j) :=
      mul_pos (Real.sqrt_pos.mpr hip) (Real.sqrt_pos.mpr hjp)
    have ham : Real.sqrt (height V i) * Real.sqrt (height V j) ≤
        (height V i + height V j) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (height V i) - Real.sqrt (height V j)),
        Real.sq_sqrt (height_nonneg V i), Real.sq_sqrt (height_nonneg V j)]
    have hlt : Real.sqrt (height V i) * Real.sqrt (height V j) *
        Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) <
          Real.sqrt (height V i) * Real.sqrt (height V j) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hc hp
    exact hlt.trans_le ham
  have hScard : 1 < S.card := by dsimp [S]; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hScard
  have hs := pairSumOn_lt S (fun i hi j hj hij => (hpair i hi j hj hij).le)
    i hi j hj hij (hpair i hi j hj hij)
  rw [pairSumOn_endpoint_average] at hs
  change pairSumOn (positiveFacetIndices V 0) _ < _ at hs
  rw [sum_height_active] at hs
  rw [energy_eq_active]
  exact hs

/-- For every facet, at least one of its ridges is strictly farther away.
Otherwise its unique nearest point would have every barycentric coordinate zero. -/
lemma exists_ridgeDistance_gt_height (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (i : Fin N) :
    ∃ j, j ≠ i ∧ height V i < ridgeDistance V i j := by
  obtain ⟨w, hw, hs, hwi, hv⟩ := facet_barycentric V i (foot_mem V hN i)
  have hsumpos : 0 < ∑ j, w j := by rw [hs]; norm_num
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mp hsumpos
  have hji : j ≠ i := by
    rintro rfl
    rw [hwi] at hj
    exact (lt_irrefl 0) hj
  refine ⟨j, hji, ?_⟩
  by_contra hnot
  have hle : ridgeDistance V i j ≤ height V i := le_of_not_gt hnot
  have hge : height V i ≤ ridgeDistance V i j :=
    Metric.infDist_le_infDist_of_subset (ridge_subset_face V i j) (ridge_nonempty V hN i j)
  have hdist : ridgeDistance V i j = height V i := le_antisymm hle hge
  obtain ⟨Y, hY, hmin⟩ := (indexedFace_compact V _).exists_infDist_eq_dist
    (ridge_nonempty V hN i j) 0
  rw [dist_zero_left] at hmin
  have hYmin : Metric.infDist 0 (closedFacet V i) = ‖Y‖ := hdist.symm.trans hmin
  have heq : foot V hN i = Y := closest_point_unique (convex_convexHull ℝ _)
    (foot_mem V hN i) (ridge_subset_face V i j hY) (height_eq_norm_foot V hN i) hYmin
  have hYj : Y ∈ closedFacet V j := by
    change Y ∈ ridge V i j at hY
    rw [ridge_symm V i j] at hY
    exact ridge_subset_face V j i hY
  have hc := coord_zero_on_facet V hV hd j hYj
  rw [← heq, ← hv, coord_barycentric V hV hd w hs] at hc
  linarith

lemma one_active_ridge_bound (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (hP : Encloses V 0)
    (hactive : (positiveFacetIndices V 0).card ≤ 1) :
    ((N : ℝ) - 1) * (∑ i, height V i) < faceDistanceSum V 0 (N - 2) := by
  obtain ⟨k, hk⟩ := exists_positive_height V hV hd hN hP
  have hz (i j : Fin N) (hij : i ≠ j) : height V i = 0 ∨ height V j = 0 := by
    by_cases hi : i ∈ positiveFacetIndices V 0
    · right
      apply height_zero_of_not_active
      intro hj
      exact hij ((Finset.card_le_one.mp hactive) i hi j hj)
    · exact Or.inl (height_zero_of_not_active V hi)
  have hle (i j : Fin N) (hij : i ≠ j) : height V i + height V j ≤ ridgeDistance V i j := by
    have hb := ridge_pair_bound V hV hd hN hP i j
    rcases hz i j hij with hi | hj
    · simpa only [hi, Real.sqrt_zero, mul_zero, zero_mul, sub_zero] using hb
    · simpa only [hj, Real.sqrt_zero, mul_zero, sub_zero] using hb
  obtain ⟨j, hjk, hstrict⟩ := exists_ridgeDistance_gt_height V hV hd hN k
  have hj : height V j = 0 := by
    rcases hz k j (Ne.symm hjk) with hk0 | hj0
    · exact False.elim ((ne_of_gt hk) hk0)
    · exact hj0
  have ht := pairSum_lt hle k j (Ne.symm hjk) (by simpa only [hj, add_zero] using hstrict)
  rwa [pairSum_endpoint_sum, Fintype.card_fin, ridge_sum_eq V hN] at ht

theorem ridge_facet_boundary_strict_zero (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (hP : Encloses V 0) :
    ((N : ℝ) - (((positiveFacetIndices V 0).card : ℝ) + 1) / 2) *
      facetDistanceSum V 0 < faceDistanceSum V 0 (N - 2) := by
  by_cases hm : 2 ≤ (positiveFacetIndices V 0).card
  · have he := active_energy_lt V hV hd hN hP hm
    have hl := ridge_sum_lower V hV hd hN hP
    rw [sum_height] at he hl
    nlinarith
  · have hmle : (positiveFacetIndices V 0).card ≤ 1 := by omega
    have hmpos := Finset.card_pos.mpr (positiveFacetIndices_nonempty V hV hd hN hP)
    have hmeq : (positiveFacetIndices V 0).card = 1 := by omega
    have h := one_active_ridge_bound V hV hd hN hP hmle
    rw [sum_height] at h
    simpa [hmeq] using h

end SimplexGeneral

open FiniteGeometry

/-- A dimension-independent boundary refinement, stated solely in terms
of actual closed-facet distances. -/
theorem shields_codimension_two_boundary_strict {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (P : E) (hP : Encloses V P) :
    ((N : ℝ) - (((positiveFacetIndices V P).card : ℝ) + 1) / 2) *
      facetDistanceSum V P < faceDistanceSum V P (N - 2) := by
  let W := translate V P
  have hW : AffineIndependent ℝ W := SimplexGeneral.affineIndependent_translate V hV P
  have h0 : Encloses W 0 := encloses_translate V P hP
  have h := SimplexGeneral.ridge_facet_boundary_strict_zero W hW hd hN h0
  rw [positiveFacetIndices_translate, facetDistanceSum_translate, faceDistanceSum_translate] at h
  exact h

/-- The larger of the universal and boundary coefficients bounds the
closed ridge sum. -/
theorem shields_codimension_two_stratified {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 4 ≤ N) (P : E) (hP : Encloses V P) :
    max ((N : ℝ) / 2) ((N : ℝ) - (((positiveFacetIndices V P).card : ℝ) + 1) / 2) *
      facetDistanceSum V P < faceDistanceSum V P (N - 2) := by
  by_cases hle : (N : ℝ) / 2 ≤
      (N : ℝ) - (((positiveFacetIndices V P).card : ℝ) + 1) / 2
  · rw [max_eq_right hle]
    exact shields_codimension_two_boundary_strict V hV hd (by omega) P hP
  · rw [max_eq_left (le_of_not_ge hle)]
    exact shields_codimension_two_strict V hV hd hN P hP

end ShieldsKazarinoff
