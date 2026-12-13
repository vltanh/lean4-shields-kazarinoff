import ShieldsKazarinoff.SimplexGeneralProjection

/-!
# Enclosure and distinctness of simplex projection normals

A first-exit argument along rays derives enclosure from the actual closed
simplex. Zero facet distances are handled by outward affine-coordinate
normals. The proof applies in every dimension at least two.
This is an uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.SimplexGeneral
open FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every nonzero ray sees a projection normal with positive scalar product.
The first affine coordinate to vanish supplies the required face. -/
theorem exists_positive_inner (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (v : E) (hv : v ≠ 0) :
    ∃ i, 0 < ⟪normal V hV hd hN i, v⟫_ℝ := by
  by_contra hn
  have hn' : ∀ i, ⟪normal V hV hd hN i, v⟫_ℝ ≤ 0 := by
    intro i
    exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)
  let l : Fin N → ℝ := fun i => coord V hV hd i 0
  let a : Fin N → ℝ := fun i => (coord V hV hd i).linear v
  have hl : ∀ i, 0 ≤ l i := coord_nonneg V hV hd hP
  have hls : (∑ i, l i) = 1 := (basis V hV hd).sum_coord_apply_eq_one 0
  have hlv : (∑ i, l i • V i) = 0 :=
    (basis V hV hd).linear_combination_coord_eq_self 0
  have has : (∑ i, a i) = 0 := coordinate_linear_sum V hV hd v
  have hav : (∑ i, a i • V i) = v := coordinate_linear_reconstruct V hV hd v
  have haneg : ∃ i, a i < 0 := by
    by_contra hh
    have hapos : ∀ i, 0 ≤ a i := by
      intro i
      exact le_of_not_gt (fun h => hh ⟨i, h⟩)
    have ha0 : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hapos j)).mp has i (mem_univ i)
    simp only [ha0, zero_smul, Finset.sum_const_zero] at hav
    exact hv hav.symm
  have haposl (i : Fin N) (hai : a i < 0) : 0 < l i := by
    by_contra hli
    have hli0 : l i = 0 := le_antisymm (le_of_not_gt hli) (hl i)
    have hhi : height V i = 0 := (height_zero_iff_coord_zero V hV hd hN hP i).mpr hli0
    have hni : ⟪normal V hV hd hN i, v⟫_ℝ = -(‖coordGradient V hV hd i‖⁻¹) * a i := by
      simp only [normal, if_pos hhi, coordNormal, real_inner_smul_left, inner_coordGradient]
      rfl
    have hnorm : 0 < ‖coordGradient V hV hd i‖ := norm_pos_iff.mpr (coordGradient_ne_zero V hV hd hN i)
    have hpos : 0 < -(‖coordGradient V hV hd i‖⁻¹) * a i :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hnorm)) hai
    rw [← hni] at hpos
    exact (not_lt_of_ge (hn' i)) hpos
  let S : Finset (Fin N) := univ.filter (fun i => a i < 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := haneg
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image (fun j => l j / (-a j)) hS
  have hai : a i < 0 := (Finset.mem_filter.mp hiS).2
  let t : ℝ := l i / (-a i)
  have ht : 0 < t := div_pos (haposl i hai) (neg_pos.mpr hai)
  let w : Fin N → ℝ := fun j => l j + t * a j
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
  have hmem := mem_facet_of_barycentric V i w hw hws hwi
  rw [hwv] at hmem
  have hsep := normal_face_lower V hV hd hN hP i hmem
  rw [inner_smul_right] at hsep
  have hhi : 0 < height V i := by
    have hne : height V i ≠ 0 := by
      intro hh
      have hc := (height_zero_iff_coord_zero V hV hd hN hP i).mp hh
      exact (ne_of_gt (haposl i hai)) hc
    exact lt_of_le_of_ne (height_nonneg V i) (Ne.symm hne)
  have hprod : t * ⟪normal V hV hd hN i, v⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hn' i)
  linarith

/-- The normal enclosure is proved from compact nearest-point geometry. -/
theorem normal_enclosing (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) : Angular.Enclosing (normal V hV hd hN) := by
  let U : Fin N → E := normal V hV hd hN
  have hmem : Encloses U (0 : E) := by
    by_contra hh
    let i₀ : Fin N := ⟨0, by omega⟩
    have hvU (i : Fin N) : U i ∈ convexHull ℝ (Set.range U) :=
      subset_convexHull ℝ _ (Set.mem_range_self i)
    obtain ⟨X, hX, hmin⟩ := ((Set.finite_range U).isCompact_convexHull ℝ).exists_infDist_eq_dist
      ⟨U i₀, hvU i₀⟩ 0
    rw [dist_zero_left] at hmin
    have hX0 : X ≠ 0 := by rintro rfl; exact hh hX
    obtain ⟨i, hi⟩ := exists_positive_inner V hV hd hN hP (-X) (neg_ne_zero.mpr hX0)
    have hproj := closest_point_inner (convex_convexHull ℝ _) hX hmin (hvU i)
    change 0 < ⟪U i, -X⟫_ℝ at hi
    rw [inner_neg_right, real_inner_comm X (U i)] at hi
    have hsq := sq_nonneg ‖X‖
    nlinarith
  exact (encloses_iff_weights U 0).mp hmem

theorem normal_pairwise_distinct (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) : Pairwise (fun i j => normal V hV hd hN i ≠ normal V hV hd hN j) := by
  intro i j hij heq
  by_cases hi : height V i = 0
  · by_cases hj : height V j = 0
    · have hneg := zero_height_inner_opposite V hV hd hN hP i hi
      have hzero := zero_height_inner_vertex V hV hd hN hP j i hj hij
      rw [heq, hzero] at hneg
      exact (lt_irrefl 0) hneg
    · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega : 2 < N)
      have hzero := zero_height_inner_vertex V hV hd hN hP i k hi hki
      have hlow := normal_vertex_lower V hV hd hN hP j k hkj
      rw [← heq, hzero] at hlow
      exact hj (le_antisymm hlow (height_nonneg V j))
  · by_cases hj : height V j = 0
    · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega : 2 < N)
      have hzero := zero_height_inner_vertex V hV hd hN hP j k hj hkj
      have hlow := normal_vertex_lower V hV hd hN hP i k hki
      rw [heq, hzero] at hlow
      exact hi (le_antisymm hlow (height_nonneg V i))
    · have hminpos : 0 < min (height V i) (height V j) := lt_min
        (lt_of_le_of_ne (height_nonneg V i) (Ne.symm hi))
        (lt_of_le_of_ne (height_nonneg V j) (Ne.symm hj))
      have hall (k : Fin N) : min (height V i) (height V j) ≤ ⟪normal V hV hd hN i, V k⟫_ℝ := by
        by_cases hki : k = i
        · subst k
          rw [heq]
          exact (min_le_right _ _).trans (normal_vertex_lower V hV hd hN hP j i hij)
        · exact (min_le_left _ _).trans (normal_vertex_lower V hV hd hN hP i k hki)
      obtain ⟨w, hw, hs, hv⟩ := (encloses_iff_weights V 0).mp hP
      have hl : min (height V i) (height V j) ≤ 0 := by
        calc
          min (height V i) (height V j) = ∑ k, w k * min (height V i) (height V j) := by
            rw [← Finset.sum_mul, hs, one_mul]
          _ ≤ ∑ k, w k * ⟪normal V hV hd hN i, V k⟫_ℝ :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hall k) (hw k))
          _ = 0 := by simp_rw [← inner_smul_right]; rw [← inner_sum, hv, inner_zero_right]
      linarith

lemma exists_positive_height (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) : ∃ i, 0 < height V i := by
  by_contra hh
  have hz (i : Fin N) : height V i = 0 := le_antisymm
    (le_of_not_gt (fun hi => hh ⟨i, hi⟩)) (height_nonneg V i)
  have hc (i : Fin N) : coord V hV hd i 0 = 0 :=
    (height_zero_iff_coord_zero V hV hd hN hP i).mp (hz i)
  have hs := (basis V hV hd).sum_coord_apply_eq_one (0 : E)
  change (∑ i, coord V hV hd i 0) = 1 at hs
  simp only [hc, Finset.sum_const_zero] at hs
  norm_num at hs


end ShieldsKazarinoff.SimplexGeneral
