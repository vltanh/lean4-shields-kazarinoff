import ShieldsKazarinoff.ShieldsFacetIndexing
import ShieldsKazarinoff.HalfspaceBounds
import ShieldsKazarinoff.TransferProjection

/-!
# Actual closed-facet projection normals

Positive face distances use the direction of the nearest point of the
closed triangular face.  At distance zero we use the outward affine
coordinate normal.  A ray-exit argument proves that these four unit
vectors enclose the origin, including boundary points of the tetrahedron.
No normal-enclosure or distance inequality is stored as an input field.
Source-only, uncompiled draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Facets

def projection (V : Config) (i : Fin 4) : FaceProjection V i :=
  Classical.choice (exists_faceProjection V i)

def height (V : Config) (i : Fin 4) : ℝ := (projection V i).height

def normal (V : Config) (hV : Nondegenerate V) (i : Fin 4) : E3 :=
  if height V i = 0 then coordNormal V hV i else (projection V i).normal

lemma height_eq (V : Config) (i : Fin 4) :
    height V i = Metric.infDist 0 (closedFace V i) := (projection V i).height_eq

lemma height_nonneg (V : Config) (i : Fin 4) : 0 ≤ height V i := norm_nonneg _

lemma coord_barycentric (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hs : (∑ i, w i) = 1) (i : Fin 4) :
    tetraCoord V hV i (∑ j, w j • V j) = w i := by
  have h := (tetraBasis V hV).coord_apply_combination_of_mem
    (s := Finset.univ) (i := i) (Finset.mem_univ i) hs
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at h
  exact h

lemma coord_nonneg (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V)
    (i : Fin 4) : 0 ≤ tetraCoord V hV i 0 := by
  obtain ⟨w, hw, hs, hv⟩ := carrier_barycentric hP
  rw [← hv, coord_barycentric V hV w hs]
  exact hw i

lemma height_zero_iff_coord_zero (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i : Fin 4) :
    height V i = 0 ↔ tetraCoord V hV i 0 = 0 := by
  constructor
  · intro hh
    have hf : (projection V i).foot = 0 := norm_eq_zero.mp hh
    have hc := coord_barycentric V hV (projection V i).coeff
      (projection V i).sum_eq_one i
    change tetraCoord V hV i (projection V i).foot = (projection V i).coeff i at hc
    rw [hf, (projection V i).diagonal] at hc
    exact hc
  · intro hc
    let w : Fin 4 → ℝ := fun j => tetraCoord V hV j 0
    have hs : (∑ j, w j) = 1 := (tetraBasis V hV).sum_coord_apply_eq_one 0
    have hv : (∑ j, w j • V j) = 0 :=
      (tetraBasis V hV).linear_combination_coord_eq_self 0
    have hm := mem_closedFace_of_barycentric V i w (coord_nonneg V hV hP) hs hc
    rw [hv] at hm
    have hdist := Metric.infDist_le_dist_of_mem (x := (0 : E3)) hm
    rw [← height_eq V i, dist_self] at hdist
    exact le_antisymm hdist (height_nonneg V i)

lemma normal_unit (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    ‖normal V hV i‖ = 1 := by
  by_cases h : height V i = 0
  · simp only [normal, if_pos h]
    exact coordNormal_norm V hV i
  · simp only [normal, if_neg h]
    exact (projection V i).normal_norm (lt_of_le_of_ne (height_nonneg V i) (Ne.symm h))

lemma zero_height_inner_vertex (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) (hi : height V i = 0) (hji : j ≠ i) :
    ⟪normal V hV i, V j⟫_ℝ = 0 := by
  have hc := (height_zero_iff_coord_zero V hV hP i).mp hi
  have hs := coord_slack V hV i (V j)
  rw [tetraCoord_vertex_other V hV i j hji, coordLevel, hc, zero_div] at hs
  simp only [normal, if_pos hi]
  linarith

lemma zero_height_inner_opposite (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i : Fin 4) (hi : height V i = 0) :
    ⟪normal V hV i, V i⟫_ℝ < 0 := by
  have hc := (height_zero_iff_coord_zero V hV hP i).mp hi
  have hs := coord_slack V hV i (V i)
  rw [tetraCoord_vertex_same, coordLevel, hc, zero_div] at hs
  have hn : 0 < ‖coordGradient V hV i‖ := norm_pos_iff.mpr (coordGradient_ne_zero V hV i)
  have hp := one_div_pos.mpr hn
  simp only [normal, if_pos hi]
  linarith

lemma normal_vertex_lower (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) (hji : j ≠ i) :
    height V i ≤ ⟪normal V hV i, V j⟫_ℝ := by
  by_cases hi : height V i = 0
  · rw [zero_height_inner_vertex V hV hP i j hi hji, hi]
  · simp only [normal, if_neg hi]
    exact (projection V i).normal_inner_lower
      (lt_of_le_of_ne (height_nonneg V i) (Ne.symm hi)) hji

lemma normal_face_lower (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i : Fin 4) {Y : E3} (hY : Y ∈ closedFace V i) :
    height V i ≤ ⟪normal V hV i, Y⟫_ℝ := by
  obtain ⟨w, hw, hs, hwi, hwY⟩ := closedFace_barycentric hY
  rw [← hwY, inner_sum]
  simp_rw [inner_smul_right]
  calc
    height V i = ∑ j, w j * height V i := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ j, w j * ⟪normal V hV i, V j⟫_ℝ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j = i
      · subst j
        simp [hwi]
      · exact mul_le_mul_of_nonneg_left (normal_vertex_lower V hV hP i j hji) (hw j)

lemma coordinate_linear_sum (V : Config) (hV : Nondegenerate V) (v : E3) :
    (∑ i, (tetraCoord V hV i).linear v) = 0 := by
  have h (i : Fin 4) : tetraCoord V hV i v =
      (tetraCoord V hV i).linear v + tetraCoord V hV i 0 :=
    congrFun (tetraCoord V hV i).decomp v
  have hv := (tetraBasis V hV).sum_coord_apply_eq_one v
  have hz := (tetraBasis V hV).sum_coord_apply_eq_one (0 : E3)
  change (∑ i, tetraCoord V hV i v) = 1 at hv
  change (∑ i, tetraCoord V hV i 0) = 1 at hz
  simp_rw [h] at hv
  rw [Finset.sum_add_distrib, hz] at hv
  linarith

lemma coordinate_linear_reconstruct (V : Config) (hV : Nondegenerate V) (v : E3) :
    (∑ i, (tetraCoord V hV i).linear v • V i) = v := by
  have h (i : Fin 4) : (tetraCoord V hV i).linear v =
      tetraCoord V hV i v - tetraCoord V hV i 0 := by
    have hd := congrFun (tetraCoord V hV i).decomp v
    linarith
  simp_rw [h, sub_smul]
  rw [Finset.sum_sub_distrib]
  have hv := (tetraBasis V hV).linear_combination_coord_eq_self v
  have hz := (tetraBasis V hV).linear_combination_coord_eq_self (0 : E3)
  change (∑ i, tetraCoord V hV i v • V i) = v at hv
  change (∑ i, tetraCoord V hV i 0 • V i) = 0 at hz
  rw [hv, hz, sub_zero]

/-- Every nonzero ray sees a projection normal with positive scalar product.
The first affine coordinate to vanish supplies the required face. -/
theorem exists_positive_inner (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (v : E3) (hv : v ≠ 0) :
    ∃ i, 0 < ⟪normal V hV i, v⟫_ℝ := by
  by_contra hn
  have hn' : ∀ i, ⟪normal V hV i, v⟫_ℝ ≤ 0 := by
    intro i
    exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)
  let l : Fin 4 → ℝ := fun i => tetraCoord V hV i 0
  let a : Fin 4 → ℝ := fun i => (tetraCoord V hV i).linear v
  have hl : ∀ i, 0 ≤ l i := coord_nonneg V hV hP
  have hls : (∑ i, l i) = 1 := (tetraBasis V hV).sum_coord_apply_eq_one 0
  have hlv : (∑ i, l i • V i) = 0 :=
    (tetraBasis V hV).linear_combination_coord_eq_self 0
  have has : (∑ i, a i) = 0 := coordinate_linear_sum V hV v
  have hav : (∑ i, a i • V i) = v := coordinate_linear_reconstruct V hV v
  have haneg : ∃ i, a i < 0 := by
    by_contra hh
    have hapos : ∀ i, 0 ≤ a i := by
      intro i
      exact le_of_not_gt (fun h => hh ⟨i, h⟩)
    have ha0 : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hapos j)).mp has i (mem_univ i)
    simp only [ha0, zero_smul, Finset.sum_const_zero] at hav
    exact hv hav.symm
  have haposl (i : Fin 4) (hai : a i < 0) : 0 < l i := by
    by_contra hli
    have hli0 : l i = 0 := le_antisymm (le_of_not_gt hli) (hl i)
    have hhi : height V i = 0 := (height_zero_iff_coord_zero V hV hP i).mpr hli0
    have hni : ⟪normal V hV i, v⟫_ℝ = -(‖coordGradient V hV i‖⁻¹) * a i := by
      simp only [normal, if_pos hhi, coordNormal, real_inner_smul_left, inner_coordGradient]
      rfl
    have hnorm : 0 < ‖coordGradient V hV i‖ := norm_pos_iff.mpr (coordGradient_ne_zero V hV i)
    have hpos : 0 < -(‖coordGradient V hV i‖⁻¹) * a i :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hnorm)) hai
    rw [← hni] at hpos
    exact (not_lt_of_ge (hn' i)) hpos
  let S : Finset (Fin 4) := univ.filter (fun i => a i < 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := haneg
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image (fun j => l j / (-a j)) hS
  have hai : a i < 0 := (Finset.mem_filter.mp hiS).2
  let t : ℝ := l i / (-a i)
  have ht : 0 < t := div_pos (haposl i hai) (neg_pos.mpr hai)
  let w : Fin 4 → ℝ := fun j => l j + t * a j
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    by_cases hj : a j < 0
    · have hminj : t ≤ l j / (-a j) := hmin j (by simp [S, hj])
      have hmul := (le_div_iff₀ (neg_pos.mpr hj)).mp hminj
      dsimp [w]
      nlinarith
    · exact add_nonneg (hl j) (mul_nonneg (le_of_lt ht) (le_of_not_gt hj))
  have hws : (∑ j, w j) = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hls, has, mul_zero, add_zero]
  have hwi : w i = 0 := by
    dsimp [w, t]
    field_simp [ne_of_lt hai]
    ring
  have hwv : (∑ j, w j • V j) = t • v := by
    simp only [w, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, hlv, hav, zero_add]
  have hmem := mem_closedFace_of_barycentric V i w hw hws hwi
  rw [hwv] at hmem
  have hsep := normal_face_lower V hV hP i hmem
  rw [inner_smul_right] at hsep
  have hhi : 0 < height V i := by
    have hne : height V i ≠ 0 := by
      intro hh
      have hc := (height_zero_iff_coord_zero V hV hP i).mp hh
      exact (ne_of_gt (haposl i hai)) hc
    exact lt_of_le_of_ne (height_nonneg V i) (Ne.symm hne)
  have hprod : t * ⟪normal V hV i, v⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hn' i)
  linarith

/-- The normal enclosure is proved from compact nearest-point geometry. -/
theorem normal_enclosing (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) : Angular.Enclosing (normal V hV) := by
  let U : Config := normal V hV
  have hmem : (0 : E3) ∈ carrier U := by
    by_contra hh
    obtain ⟨X, hX, hmin⟩ := (isCompact_carrier U).exists_infDist_eq_dist
      ⟨U 0, vertex_mem_carrier U 0⟩ 0
    rw [dist_zero_left] at hmin
    have hX0 : X ≠ 0 := by rintro rfl; exact hh hX
    obtain ⟨i, hi⟩ := exists_positive_inner V hV hP (-X) (neg_ne_zero.mpr hX0)
    have hproj := closest_point_inner (convex_convexHull ℝ _) hX hmin (vertex_mem_carrier U i)
    rw [inner_neg_right, real_inner_comm X (U i)] at hi
    have hsq := sq_nonneg ‖X‖
    change ‖X‖ ^ 2 ≤ ⟪X, normal V hV i⟫_ℝ at hproj
    nlinarith
  obtain ⟨w, hw, hs, hv⟩ := carrier_barycentric hmem
  exact ⟨w, hw, hs, hv⟩

theorem normal_pairwise_distinct (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) : Pairwise (fun i j => normal V hV i ≠ normal V hV j) := by
  intro i j hij heq
  by_cases hi : height V i = 0
  · by_cases hj : height V j = 0
    · have hneg := zero_height_inner_opposite V hV hP i hi
      have hzero := zero_height_inner_vertex V hV hP j i hj hij
      rw [heq, hzero] at hneg
      exact (lt_irrefl 0) hneg
    · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 4)
      have hzero := zero_height_inner_vertex V hV hP i k hi hki
      have hlow := normal_vertex_lower V hV hP j k hkj
      rw [← heq, hzero] at hlow
      exact hj (le_antisymm hlow (height_nonneg V j))
  · by_cases hj : height V j = 0
    · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 4)
      have hzero := zero_height_inner_vertex V hV hP j k hj hkj
      have hlow := normal_vertex_lower V hV hP i k hki
      rw [heq, hzero] at hlow
      exact hi (le_antisymm hlow (height_nonneg V i))
    · have hminpos : 0 < min (height V i) (height V j) := lt_min
        (lt_of_le_of_ne (height_nonneg V i) (Ne.symm hi))
        (lt_of_le_of_ne (height_nonneg V j) (Ne.symm hj))
      have hall (k : Fin 4) : min (height V i) (height V j) ≤ ⟪normal V hV i, V k⟫_ℝ := by
        by_cases hki : k = i
        · subst k
          rw [heq]
          exact (min_le_right _ _).trans (normal_vertex_lower V hV hP j i hij)
        · exact (min_le_left _ _).trans (normal_vertex_lower V hV hP i k hki)
      obtain ⟨w, hw, hs, hv⟩ := carrier_barycentric hP
      have hl : min (height V i) (height V j) ≤ 0 := by
        calc
          min (height V i) (height V j) = ∑ k, w k * min (height V i) (height V j) := by
            rw [← Finset.sum_mul, hs, one_mul]
          _ ≤ ∑ k, w k * ⟪normal V hV i, V k⟫_ℝ :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hall k) (hw k))
          _ = 0 := by simp_rw [← inner_smul_right]; rw [← inner_sum, hv, inner_zero_right]
      linarith

lemma exists_positive_height (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) : ∃ i, 0 < height V i := by
  by_contra hh
  have hz (i : Fin 4) : height V i = 0 := le_antisymm
    (le_of_not_gt (fun hi => hh ⟨i, hi⟩)) (height_nonneg V i)
  have hc (i : Fin 4) : tetraCoord V hV i 0 = 0 :=
    (height_zero_iff_coord_zero V hV hP i).mp (hz i)
  have hs := (tetraBasis V hV).sum_coord_apply_eq_one (0 : E3)
  change (∑ i, tetraCoord V hV i 0) = 1 at hs
  simp only [hc, Finset.sum_const_zero] at hs
  norm_num at hs

end ShieldsKazarinoff.Facets
