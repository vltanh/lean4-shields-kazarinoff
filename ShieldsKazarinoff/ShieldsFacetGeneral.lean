import ShieldsKazarinoff.SimplexGeneralGeometry
import ShieldsKazarinoff.FinitePairsGeneral
import ShieldsKazarinoff.ShieldsFacetIndexing
import ShieldsKazarinoff.HalfspaceBounds
import ShieldsKazarinoff.AngularGeneral

/-!
# Higher-dimensional Shields inequality for closed ridges and facets

For an n-simplex, n ≥ 3, and every point of its closed convex hull, the sum
of distances to its closed codimension-two faces is greater than (n+1)/2
times the sum of distances to its closed facets. The construction includes
boundary points and uses actual nearest points of the compact faces.

All statements below are source drafts. No compiler or build was run.
The coefficient is a proved lower bound in this draft, not a sharpness claim.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace SimplexGeneral
open FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ridge (V : Fin N → E) (i j : Fin N) : Set E :=
  indexedFace V ({i, j} : Finset (Fin N))ᶜ

def ridgeDistance (V : Fin N → E) (i j : Fin N) : ℝ := Metric.infDist 0 (ridge V i j)

lemma ridge_symm (V : Fin N → E) (i j : Fin N) : ridge V i j = ridge V j i := by
  simp only [ridge, Finset.pair_comm]

lemma ridgeDistance_symm (V : Fin N → E) (i j : Fin N) :
    ridgeDistance V i j = ridgeDistance V j i := by rw [ridgeDistance, ridgeDistance, ridge_symm]

lemma ridge_nonempty (V : Fin N → E) (hN : 3 ≤ N) (i j : Fin N) : (ridge V i j).Nonempty := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega : 2 < N)
  exact indexedFace_nonempty V ⟨k, by simp [hki, hkj]⟩

lemma ridge_subset_face (V : Fin N → E) (i j : Fin N) : ridge V i j ⊆ closedFacet V i := by
  apply indexedFace_mono
  intro k hk
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  simp [hk'.1]

lemma ridge_inner_lower (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) {Y : E} (hY : Y ∈ ridge V i j) :
    height V i ≤ ⟪normal V hV hd hN i, Y⟫_ℝ ∧ height V j ≤ ⟪normal V hV hd hN j, Y⟫_ℝ := by
  refine ⟨normal_face_lower V hV hd hN hP i (ridge_subset_face V i j hY), ?_⟩
  rw [ridge_symm] at hY
  exact normal_face_lower V hV hd hN hP j (ridge_subset_face V j i hY)

lemma cosine_pos (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) (hij : i ≠ j) :
    0 < Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) := by
  by_contra hh
  have hc : Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) = 0 :=
    le_antisymm (le_of_not_gt hh) (Angular.cosine_nonneg _ _)
  have hsum : normal V hV hd hN i + normal V hV hd hN j = 0 := by
    have hn := Angular.cosine_eq_half_norm _ _ (normal_unit V hV hd hN i) (normal_unit V hV hd hN j)
    rw [hc] at hn
    exact norm_eq_zero.mp (by linarith)
  obtain ⟨Y, hY⟩ := ridge_nonempty V hN i j
  obtain ⟨hiY, hjY⟩ := ridge_inner_lower V hV hd hN hP i j hY
  obtain ⟨hi, hj⟩ := Halfspace.zero_cosine_forces_zero_thresholds
    _ _ Y (normal_unit V hV hd hN i) (normal_unit V hV hd hN j)
    _ _ (height_nonneg V i) (height_nonneg V j) hiY hjY hc
  have hneg := zero_height_inner_opposite V hV hd hN hP i hi
  have hzero := zero_height_inner_vertex V hV hd hN hP j i hj hij
  have hinner := congrArg (fun z : E => ⟪z, V i⟫_ℝ) hsum
  rw [inner_add_left, inner_zero_left, hzero] at hinner
  linarith

lemma ridge_pair_bound (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) :
    height V i + height V j - Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) *
      Real.sqrt (height V i) * Real.sqrt (height V j) ≤ ridgeDistance V i j := by
  exact Halfspace.infDist_ge_pair_bound (ridge V i j) (ridge_nonempty V hN i j)
    _ _ (normal_unit V hV hd hN i) (normal_unit V hV hd hN j) _ _
    (height_nonneg V i) (height_nonneg V j)
    (fun Y hY => (ridge_inner_lower V hV hd hN hP i j hY).1)
    (fun Y hY => (ridge_inner_lower V hV hd hN hP i j hY).2)

lemma ridge_reciprocal_bound (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) (hij : i ≠ j) :
    height V i + height V j - 2 * Real.sqrt (height V i) * Real.sqrt (height V j) +
      Real.sqrt (height V i) * Real.sqrt (height V j) /
        Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) ≤ ridgeDistance V i j := by
  exact Halfspace.infDist_ge_reciprocal_bound (ridge V i j) (ridge_nonempty V hN i j)
    _ _ (normal_unit V hV hd hN i) (normal_unit V hV hd hN j) _ _
    (height_nonneg V i) (height_nonneg V j)
    (fun Y hY => (ridge_inner_lower V hV hd hN hP i j hY).1)
    (fun Y hY => (ridge_inner_lower V hV hd hN hP i j hY).2)
    (cosine_pos V hV hd hN hP i j hij)

lemma ridgeDistance_lower (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) :
    height V i ≤ ridgeDistance V i j ∧ height V j ≤ ridgeDistance V i j ∧
      height V i + height V j ≤
        2 * Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) * ridgeDistance V i j := by
  obtain ⟨Y, hY, hmin⟩ := (indexedFace_compact V _).exists_infDist_eq_dist
    (ridge_nonempty V hN i j) 0
  rw [dist_zero_left] at hmin
  obtain ⟨hi, hj⟩ := ridge_inner_lower V hV hd hN hP i j hY
  have hh := Halfspace.thresholds_le_norm _ _ Y (normal_unit V hV hd hN i) (normal_unit V hV hd hN j)
    _ _ hi hj
  simpa only [← hmin, ridgeDistance] using hh

lemma ridge_sum_eq (V : Fin N → E) (hN : 3 ≤ N) :
    pairSum (ridgeDistance V) = faceDistanceSum V 0 (N - 2) := by
  simpa only [Fintype.card_fin] using
    pairSum_complementary_faces V (0 : E) (by simpa using (show 2 ≤ N by omega))

lemma sum_height_pos (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (hP : Encloses V 0) :
    0 < ∑ i, height V i := by
  obtain ⟨i, hi⟩ := exists_positive_height V hV hd hN hP
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => height_nonneg V j)).mpr
    ⟨i, mem_univ i, hi⟩

/-- Summation retains the entire angular deficit, before applying any
universal spectral estimate. -/
lemma ridge_sum_lower (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (hP : Encloses V 0) :
    ((N : ℝ) - 1) * (∑ i, height V i) -
      Angular.energy (normal V hV hd hN) (fun i => Real.sqrt (height V i)) ≤
        faceDistanceSum V 0 (N - 2) := by
  have h := pairSum_mono (fun i j _ => ridge_pair_bound V hV hd hN hP i j)
  rw [ridge_sum_eq V hN] at h
  have henergy : pairSum (fun i j =>
      Angular.cosine (normal V hV hd hN i) (normal V hV hd hN j) *
        Real.sqrt (height V i) * Real.sqrt (height V j)) =
      Angular.energy (normal V hV hd hN) (fun i => Real.sqrt (height V i)) := by
    unfold pairSum Angular.energy
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [pairSum_sub, pairSum_endpoint_sum, Fintype.card_fin, henergy] at h
  exact h

/-- Origin-centered form, including all boundary strata. -/
theorem ridge_facet_strict_zero (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 4 ≤ N) (hP : Encloses V 0) :
    (N : ℝ) / 2 * facetDistanceSum V 0 < faceDistanceSum V 0 (N - 2) := by
  have hN₃ : 3 ≤ N := by omega
  have hp : ∃ i, 0 < Real.sqrt (height V i) := by
    obtain ⟨i, hi⟩ := exists_positive_height V hV hd hN₃ hP
    exact ⟨i, Real.sqrt_pos.mpr hi⟩
  have he := Angular.general_energy_lt hN (normal V hV hd hN₃)
    (normal_unit V hV hd hN₃) (normal_enclosing V hV hd hN₃ hP)
    (fun i => Real.sqrt (height V i)) (fun i => Real.sqrt_nonneg _)
    (normal_pairwise_distinct V hV hd hN₃ hP) hp
  simp_rw [Real.sq_sqrt (height_nonneg V _)] at he
  have hl := ridge_sum_lower V hV hd hN₃ hP
  rw [sum_height] at he hl
  nlinarith

end SimplexGeneral

open FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed-facet sum is positive for every point of a full-dimensional
nondegenerate simplex. -/
theorem simplex_facetDistanceSum_pos (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (P : E) (hP : Encloses V P) :
    0 < facetDistanceSum V P := by
  let W := translate V P
  have hW : AffineIndependent ℝ W := SimplexGeneral.affineIndependent_translate V hV P
  have h0 : Encloses W 0 := encloses_translate V P hP
  have h := SimplexGeneral.sum_height_pos W hW hd hN h0
  rw [SimplexGeneral.sum_height, facetDistanceSum_translate] at h
  exact h

/-- Higher-dimensional Shields inequality for the actual closed faces.
The assumptions are affine independence, full dimension, and membership
in the closed simplex; projection regularity is not an assumption. -/
theorem shields_codimension_two_strict (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 4 ≤ N) (P : E) (hP : Encloses V P) :
    (N : ℝ) / 2 * facetDistanceSum V P < faceDistanceSum V P (N - 2) := by
  let W := translate V P
  have hW : AffineIndependent ℝ W := SimplexGeneral.affineIndependent_translate V hV P
  have h0 : Encloses W 0 := encloses_translate V P hP
  have h := SimplexGeneral.ridge_facet_strict_zero W hW hd hN h0
  rw [facetDistanceSum_translate, faceDistanceSum_translate] at h
  exact h

/-- Euclidean n-simplex formulation: `faceDistanceSum ... m` counts faces
with m vertices, hence dimension m-1. -/
theorem shields_codimension_two_euclidean {n : ℕ} (hn : 3 ≤ n)
    (V : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (hV : AffineIndependent ℝ V)
    (P : EuclideanSpace ℝ (Fin n)) (hP : Encloses V P) :
    ((n : ℝ) + 1) / 2 * faceDistanceSum V P n < faceDistanceSum V P (n - 1) := by
  have hd : n + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by simp
  have h := shields_codimension_two_strict V hV hd (by omega) P hP
  have hfacet : faceDistanceSum V P n = facetDistanceSum V P := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using
      faceDistanceSum_codim_one V P (by simp : 0 < Fintype.card (Fin (n + 1)))
  rw [← hfacet] at h
  have hsub : n + 1 - 2 = n - 1 := by omega
  simpa only [hsub, Nat.cast_add, Nat.cast_one] using h

end ShieldsKazarinoff

