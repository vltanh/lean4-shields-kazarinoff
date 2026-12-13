import ShieldsKazarinoff.SimplexGeneralCoordinates
import ShieldsKazarinoff.AngularBasic

/-!
# Projection normals of closed simplex facets in arbitrary dimension

The closest point belongs to the actual closed facet. At height zero the
outward affine-coordinate normal supplies its direction. All projection
inequalities below are consequences of nearest-point optimality.
This is an uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.SimplexGeneral
open FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma facet_nonempty (V : Fin N → E) (hN : 3 ≤ N) (i : Fin N) :
    (closedFacet V i).Nonempty := by
  obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
  exact ⟨V j, vertex_mem_indexedFace V (by simp [hji])⟩

/-- The actual metric distance to the facet opposite vertex `i`. -/
def height (V : Fin N → E) (i : Fin N) : ℝ :=
  faceDistance V 0 (univ.erase i)

lemma height_nonneg (V : Fin N → E) (i : Fin N) : 0 ≤ height V i :=
  Metric.infDist_nonneg

lemma exists_foot (V : Fin N → E) (hN : 3 ≤ N) (i : Fin N) :
    ∃ X ∈ closedFacet V i, height V i = ‖X‖ := by
  obtain ⟨X, hX, hmin⟩ := (indexedFace_compact V (univ.erase i)).exists_infDist_eq_dist
    (facet_nonempty V hN i) 0
  exact ⟨X, hX, by simpa only [dist_zero_left] using hmin⟩

def foot (V : Fin N → E) (hN : 3 ≤ N) (i : Fin N) : E :=
  Classical.choose (exists_foot V hN i)

lemma foot_mem (V : Fin N → E) (hN : 3 ≤ N) (i : Fin N) :
    foot V hN i ∈ closedFacet V i := (Classical.choose_spec (exists_foot V hN i)).1

lemma height_eq_norm_foot (V : Fin N → E) (hN : 3 ≤ N) (i : Fin N) :
    height V i = ‖foot V hN i‖ := (Classical.choose_spec (exists_foot V hN i)).2

/-- A dimension-free nearest-point variational inequality. -/
theorem closest_point_inner
    {K : Set E} (hK : Convex ℝ K) {X : E} (hX : X ∈ K)
    (hmin : Metric.infDist 0 K = ‖X‖) {Y : E} (hY : Y ∈ K) :
    ‖X‖ ^ 2 ≤ ⟪X, Y⟫_ℝ := by
  have hnorm : ‖(0 : E) - X‖ = ⨅ w : K, ‖(0 : E) - w‖ := by
    simpa only [Metric.infDist_eq_iInf, dist_zero_left, zero_sub, norm_neg]
      using hmin.symm
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hX).mp hnorm Y hY
  simp only [zero_sub, inner_neg_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

lemma closest_point_unique
    {K : Set E} (hK : Convex ℝ K) {X Y : E}
    (hX : X ∈ K) (hY : Y ∈ K)
    (hminX : Metric.infDist 0 K = ‖X‖)
    (hminY : Metric.infDist 0 K = ‖Y‖) : X = Y := by
  have h₁ := closest_point_inner hK hX hminX hY
  have h₂ := closest_point_inner hK hY hminY hX
  have hsq := norm_sub_sq_real X Y
  rw [real_inner_comm X Y] at h₂
  have hz : ‖X - Y‖ = 0 := by nlinarith [norm_nonneg (X - Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

lemma foot_inner_lower (V : Fin N → E) (hN : 3 ≤ N) (i : Fin N)
    {Y : E} (hY : Y ∈ closedFacet V i) :
    height V i ^ 2 ≤ ⟪foot V hN i, Y⟫_ℝ := by
  rw [height_eq_norm_foot V hN i]
  exact closest_point_inner (convex_convexHull ℝ _) (foot_mem V hN i)
    (height_eq_norm_foot V hN i) hY

lemma height_zero_iff_coord_zero (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i : Fin N) :
    height V i = 0 ↔ coord V hV hd i 0 = 0 := by
  constructor
  · intro hh
    have hf : foot V hN i = 0 := norm_eq_zero.mp
      ((height_eq_norm_foot V hN i).symm.trans hh)
    have hc := coord_zero_on_facet V hV hd i (foot_mem V hN i)
    simpa only [hf] using hc
  · intro hc
    let w : Fin N → ℝ := fun j => coord V hV hd j 0
    have hs : (∑ j, w j) = 1 := (basis V hV hd).sum_coord_apply_eq_one 0
    have hv : (∑ j, w j • V j) = 0 :=
      (basis V hV hd).linear_combination_coord_eq_self 0
    have hm := mem_facet_of_barycentric V i w (coord_nonneg V hV hd hP) hs hc
    rw [hv] at hm
    have hdist := Metric.infDist_le_dist_of_mem (x := (0 : E)) hm
    rw [dist_self] at hdist
    exact le_antisymm hdist (height_nonneg V i)

lemma facetDistance_zero_iff_coord_zero (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (P : E) (hP : Encloses V P) (i : Fin N) :
    faceDistance V P (univ.erase i) = 0 ↔ coord V hV hd i P = 0 := by
  constructor
  · intro hh
    obtain ⟨X, hX, hmin⟩ := (indexedFace_compact V (univ.erase i)).exists_infDist_eq_dist
      (facet_nonempty V hN i) P
    have hPX : P = X := dist_eq_zero.mp (hmin.symm.trans hh)
    rw [hPX]
    exact coord_zero_on_facet V hV hd i hX
  · intro hc
    let w : Fin N → ℝ := fun j => coord V hV hd j P
    have hs : (∑ j, w j) = 1 := (basis V hV hd).sum_coord_apply_eq_one P
    have hv : (∑ j, w j • V j) = P :=
      (basis V hV hd).linear_combination_coord_eq_self P
    have hm := mem_facet_of_barycentric V i w (coord_nonneg_at V hV hd P hP) hs hc
    rw [hv] at hm
    have hdist := Metric.infDist_le_dist_of_mem (x := P) hm
    rw [dist_self] at hdist
    exact le_antisymm hdist (faceDistance_nonneg V P _)

def normal (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (i : Fin N) : E :=
  if height V i = 0 then coordNormal V hV hd i else (height V i)⁻¹ • foot V hN i

lemma normal_unit (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (i : Fin N) :
    ‖normal V hV hd hN i‖ = 1 := by
  by_cases hi : height V i = 0
  · simp only [normal, if_pos hi]
    exact coordNormal_norm V hV hd hN i
  · have hp : 0 < height V i := lt_of_le_of_ne (height_nonneg V i) (Ne.symm hi)
    rw [normal, if_neg hi, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), ← height_eq_norm_foot V hN i]
    exact inv_mul_cancel₀ hi

lemma zero_height_inner_vertex (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) (hi : height V i = 0) (hji : j ≠ i) :
    ⟪normal V hV hd hN i, V j⟫_ℝ = 0 := by
  have hc := (height_zero_iff_coord_zero V hV hd hN hP i).mp hi
  have hs := coord_slack V hV hd i (V j)
  rw [coord_vertex_other V hV hd i j hji, coordLevel, hc, zero_div] at hs
  simp only [normal, if_pos hi]
  linarith

lemma zero_height_inner_opposite (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i : Fin N) (hi : height V i = 0) :
    ⟪normal V hV hd hN i, V i⟫_ℝ < 0 := by
  have hc := (height_zero_iff_coord_zero V hV hd hN hP i).mp hi
  have hs := coord_slack V hV hd i (V i)
  rw [coord_vertex_same, coordLevel, hc, zero_div] at hs
  have hn : 0 < ‖coordGradient V hV hd i‖ :=
    norm_pos_iff.mpr (coordGradient_ne_zero V hV hd hN i)
  have hp := one_div_pos.mpr hn
  simp only [normal, if_pos hi]
  linarith

/-- Every point of the closed facet satisfies the constructed supporting bound. -/
lemma normal_face_lower (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i : Fin N) {Y : E} (hY : Y ∈ closedFacet V i) :
    height V i ≤ ⟪normal V hV hd hN i, Y⟫_ℝ := by
  by_cases hi : height V i = 0
  · have hc := (height_zero_iff_coord_zero V hV hd hN hP i).mp hi
    have hs := coord_slack V hV hd i Y
    rw [coord_zero_on_facet V hV hd i hY, coordLevel, hc, zero_div] at hs
    rw [normal, if_pos hi, hi]
    linarith
  · have hp : 0 < height V i := lt_of_le_of_ne (height_nonneg V i) (Ne.symm hi)
    rw [normal, if_neg hi, real_inner_smul_left, inv_mul_eq_div]
    apply (le_div_iff₀ hp).mpr
    simpa only [pow_two] using foot_inner_lower V hN i hY

lemma normal_vertex_lower (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N)
    (hP : Encloses V 0) (i j : Fin N) (hji : j ≠ i) :
    height V i ≤ ⟪normal V hV hd hN i, V j⟫_ℝ :=
  normal_face_lower V hV hd hN hP i (vertex_mem_indexedFace V (by simp [hji]))

lemma sum_height (V : Fin N → E) : (∑ i, height V i) = facetDistanceSum V 0 := rfl

end ShieldsKazarinoff.SimplexGeneral
