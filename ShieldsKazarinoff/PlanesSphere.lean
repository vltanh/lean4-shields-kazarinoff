module

public import ShieldsKazarinoff.PlanesAlgebra
public import ShieldsKazarinoff.PlanesBall
public import ShieldsKazarinoff.PlanesCoordinates
public import ShieldsKazarinoff.PlanesCone

/-!
# Tetrahedral minimum-ball support

The circumcenter argument uses a planar cone estimate and normalized
projection coordinates at each vertex.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

/-- The ray towards the negative horizontal direction meets the base
triangle.  A conic Carathéodory reduction in the two-dimensional plane gives
two generators; equality in the subsequent Cauchy bound would duplicate a
circle vertex. -/
theorem planar_circle_ray_bound (axis v : E3) (W : Fin 3 → E3) (R t : ℝ)
    (haxis : ‖axis‖ = 1) (hv : v ≠ 0) (hvaxis : ⟪v, axis⟫ = 0)
    (hR : 0 ≤ R) (hW : ∀ j, ‖W j‖ = R)
    (hWaxis : ∀ j, ⟪W j, axis⟫ = 0) (hinj : Function.Injective W)
    (ht : 0 < t) (hray : -t • v ∈ convexHull ℝ (Set.range W)) :
    ⟪v, ∑ j, W j⟫ < ‖v‖ * R := by
  obtain ⟨β, hβ, ⟨k, hk⟩, hcomb⟩ := planar_sparse_weights axis W haxis hWaxis hray
  have hne : ∀ i j : Fin 3, i ≠ j → W i ≠ W j := by
    intro i j hij heq
    exact hij (hinj heq)
  fin_cases k
  · change β 0 = 0 at hk
    have h := two_generator_circle_projection v (W 1) (W 2) (W 0)
      hv hR (hW 1) (hW 2) (hW 0) (hne 1 0 (by decide)) (hne 2 0 (by decide))
      ht (hβ 1) (hβ 2) (by simpa [Fin.sum_univ_three, hk] using hcomb)
    simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using h
  · change β 1 = 0 at hk
    have h := two_generator_circle_projection v (W 0) (W 2) (W 1)
      hv hR (hW 0) (hW 2) (hW 1) (hne 0 1 (by decide)) (hne 2 1 (by decide))
      ht (hβ 0) (hβ 2) (by simpa [Fin.sum_univ_three, hk] using hcomb)
    simpa [Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using h
  · change β 2 = 0 at hk
    have h := two_generator_circle_projection v (W 0) (W 1) (W 2)
      hv hR (hW 0) (hW 1) (hW 2) (hne 0 2 (by decide)) (hne 1 2 (by decide))
      ht (hβ 0) (hβ 1) (by simpa [Fin.sum_univ_three, hk] using hcomb)
    simpa [Fin.sum_univ_three, add_assoc] using h

structure CircumcenterVertexCoordinates (V : Config) (m : PlaneModel V)
    (R : ℝ) (i : Fin 4) where
  a : ℝ
  h : ℝ
  a_pos : 0 < a
  a_le_one : a ≤ 1
  h_pos : 0 < h
  h_le_one : h ≤ 1
  axis : E3
  axis_norm : ‖axis‖ = 1
  horizontal : E3
  horizontal_orthogonal : ⟪horizontal, axis⟫ = 0
  horizontal_norm_sq : ‖horizontal‖ ^ 2 = 1 - a ^ 2
  circle : Fin 3 → E3
  circle_orthogonal : ∀ j, ⟪circle j, axis⟫ = 0
  circle_norm_sq : ∀ j, ‖circle j‖ ^ 2 = 1 - h ^ 2
  circle_injective : Function.Injective circle
  ray_in_triangle : -(h / a) • horizontal ∈ convexHull ℝ (Set.range circle)
  altitude_eq : m.slack i (V i) = R * (a + h)
  edge_sum_eq :
    (∑ j, dist (V i) (V j) ^ 2) = R ^ 2 *
      (6 + 6 * a * h - 2 * ⟪horizontal, ∑ j, circle j⟫)

/-- Normalize the ball about its center, use the outward normal of the
opposite face as the vertical axis, and project the three opposite vertices
onto its horizontal direction.  Positive support weights give `a,h>0` and
the ray membership. -/
theorem four_support_vertex_coordinates (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 4) (m : PlaneModel V) (i : Fin 4) :
    Nonempty (CircumcenterVertexCoordinates V m (enclosingRadius V s.center) i) := by
  classical
  let R := enclosingRadius V s.center
  have hR : 0 < R := enclosingRadius_pos V hV s.center
  have hRne : R ≠ 0 := ne_of_gt hR
  have hall : s.indices = Finset.univ := s.indices.eq_univ_of_card (by simpa using hcard)
  have hw : ∀ j, 0 < s.weight j := by
    intro j
    exact (s.mem_indices j).mp (by rw [hall]; simp)
  have hcircle : ∀ j, dist s.center (V j) = R := fun j => s.boundary j (hw j)
  let Y : Fin 4 → E3 := fun j => R⁻¹ • (V j - s.center)
  have hYnorm : ∀ j, ‖Y j‖ = 1 := by
    intro j
    have hd : ‖V j - s.center‖ = R := by
      simpa [dist_eq_norm, norm_sub_rev] using hcircle j
    simp [Y, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hd, hRne]
  have hRY : ∀ j, R • Y j = V j - s.center := by
    intro j
    simp [Y, smul_smul, hRne]
  have hYbalance : (∑ j, s.weight j • Y j) = 0 := by
    calc
      (∑ j, s.weight j • Y j) =
          R⁻¹ • (∑ j, s.weight j • (V j - s.center)) := by
        simp [Y, Finset.smul_sum, smul_smul, mul_comm]
      _ = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, s.combination,
          ← Finset.sum_smul, s.weight_sum, one_smul, sub_self, smul_zero]
  let H := m.slack i (V i)
  have hH : 0 < H := m.vertex_slack_pos i
  let b := 1 - s.weight i
  have hbase_sum : (∑ j : Fin 3, s.weight (i.succAbove j)) = b := by
    have hs := s.weight_sum
    rw [Fin.sum_univ_succAbove _ i] at hs
    dsimp [b]
    linarith
  have hb : 0 < b := by
    rw [← hbase_sum]
    exact Finset.sum_pos (fun j _ => hw (i.succAbove j)) Finset.univ_nonempty
  have hbne : b ≠ 0 := ne_of_gt hb
  have hslack : m.slack i s.center = s.weight i * H := by
    rw [← s.combination, m.slack_barycentric i s.weight s.weight_sum]
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [m.vertex_slack_eq_zero hji, mul_zero]
    · simp
  let a := b * H / R
  let h := s.weight i * H / R
  have ha : 0 < a := div_pos (mul_pos hb hH) hR
  have hh : 0 < h := div_pos (mul_pos (hw i) hH) hR
  let n := m.normal i
  have hn : ‖n‖ = 1 := m.unit i
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hYi : ⟪Y i, n⟫ = -a := by
    simp only [Y, real_inner_smul_left, inner_sub_left]
    rw [real_inner_comm n (V i), real_inner_comm n s.center]
    change R⁻¹ * (⟪m.normal i, V i⟫ - ⟪m.normal i, s.center⟫) = -a
    dsimp [PlaneModel.slack, H] at hslack
    dsimp [a, b, H, PlaneModel.slack]
    field_simp [hRne]
    nlinarith [hslack]
  have hYbase : ∀ j : Fin 3, ⟪Y (i.succAbove j), n⟫ = h := by
    intro j
    simp only [Y, real_inner_smul_left, inner_sub_left]
    rw [real_inner_comm n (V (i.succAbove j)), real_inner_comm n s.center]
    change R⁻¹ * (⟪m.normal i, V (i.succAbove j)⟫ -
      ⟪m.normal i, s.center⟫) = h
    rw [m.facet_eq i (i.succAbove j) (Fin.succAbove_ne i j)]
    change R⁻¹ * m.slack i s.center = h
    rw [hslack]
    dsimp [h]
    ring
  have hale : a ≤ 1 := by
    have hc := neg_le_of_abs_le (abs_real_inner_le_norm (Y i) n)
    rw [hYnorm i, hn, hYi] at hc
    linarith
  have hhle : h ≤ 1 := by
    have hc := real_inner_le_norm (Y (i.succAbove 0)) n
    rw [hYnorm, hn, hYbase] at hc
    linarith
  let v := Y i + a • n
  let W : Fin 3 → E3 := fun j => Y (i.succAbove j) - h • n
  have hvn : ⟪v, n⟫ = 0 := by
    simp [v, inner_add_left, real_inner_smul_left, hYi, hnn, hn]
  have hWn : ∀ j, ⟪W j, n⟫ = 0 := by
    intro j
    simp [W, inner_sub_left, real_inner_smul_left, hYbase, hnn, hn]
  have hvnorm : ‖v‖ ^ 2 = 1 - a ^ 2 := by
    dsimp [v]
    rw [norm_add_sq_real]
    simp only [hYnorm, real_inner_smul_right, hYi, norm_smul, hn,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hWnorm : ∀ j, ‖W j‖ ^ 2 = 1 - h ^ 2 := by
    intro j
    dsimp [W]
    rw [norm_sub_sq_real]
    simp only [hYnorm, real_inner_smul_right, hYbase, norm_smul, hn,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hWinj : Function.Injective W := by
    intro j k heq
    have hYe : Y (i.succAbove j) = Y (i.succAbove k) := by
      have heq' := congrArg (fun X : E3 => X + h • n) heq
      simpa [W] using heq'
    have hVsub : V (i.succAbove j) - s.center = V (i.succAbove k) - s.center := by
      simpa [hRY] using congrArg (fun X : E3 => R • X) hYe
    have hVe : V (i.succAbove j) = V (i.succAbove k) := by
      simpa using congrArg (fun X : E3 => X + s.center) hVsub
    exact Fin.succAbove_right_injective (hV.injective hVe)
  have hbase_balance : (∑ j : Fin 3, s.weight (i.succAbove j) • Y (i.succAbove j)) =
      -(s.weight i • Y i) := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [Fin.sum_univ_succAbove _ i] using hYbalance
  have hratio : h / a = s.weight i / b := by
    dsimp [h, a]
    field_simp [hRne, hbne, ne_of_gt hH]
  let q : Fin 3 → ℝ := fun j => s.weight (i.succAbove j) / b
  have hq : ∀ j, 0 ≤ q j := fun j => div_nonneg (hw (i.succAbove j)).le hb.le
  have hqsum : (∑ j, q j) = 1 := by
    dsimp [q]
    rw [← Finset.sum_div, hbase_sum, div_self hbne]
  have hqW : (∑ j, q j • W j) = -(h / a) • v := by
    calc
      (∑ j, q j • W j) =
          b⁻¹ • (∑ j, s.weight (i.succAbove j) • W j) := by
        simp [q, Finset.smul_sum, div_eq_mul_inv, smul_smul, mul_comm]
      _ = b⁻¹ • (-(s.weight i • Y i) - (b * h) • n) := by
        simp only [W, smul_sub, smul_smul, Finset.sum_sub_distrib,
          hbase_balance, ← Finset.sum_smul, ← Finset.sum_mul, hbase_sum]
      _ = -(h / a) • v := by
        rw [hratio]
        dsimp [v]
        have hab : (s.weight i / b) * a = h := by
          rw [← hratio]
          exact div_mul_cancel₀ _ (ne_of_gt ha)
        simp only [smul_sub, smul_neg, smul_smul, smul_add]
        rw [show b⁻¹ * (b * h) = h by field_simp [hbne]]
        rw [show -(s.weight i / b) * a = -h by nlinarith only [hab]]
        simp [div_eq_mul_inv, mul_comm, sub_eq_add_neg, neg_smul]
  have hray : -(h / a) • v ∈ convexHull ℝ (Set.range W) := by
    rw [← hqW]
    exact (convex_convexHull ℝ (Set.range W)).sum_mem
      (fun j _ => hq j) hqsum
      (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self j))
  have hAlt : m.slack i (V i) = R * (a + h) := by
    dsimp [a, h, b, H]
    field_simp [hRne]
    ring
  have hscaled_dist : ∀ j, dist (V i) (V j) ^ 2 = R ^ 2 * ‖Y i - Y j‖ ^ 2 := by
    intro j
    have heq : V i - V j = R • (Y i - Y j) := by
      rw [smul_sub, hRY i, hRY j]
      abel
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hface_inner : ∀ j : Fin 3,
      ⟪v, W j⟫ = ⟪Y i, Y (i.succAbove j)⟫ + a * h := by
    intro j
    simp only [v, W, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hYi, hnn]
    rw [real_inner_comm (Y (i.succAbove j)) n, hYbase]
    ring
  have hEdge : (∑ j, dist (V i) (V j) ^ 2) =
      R ^ 2 * (6 + 6 * a * h - 2 * ⟪v, ∑ j, W j⟫) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    have hterm : ∀ j : Fin 3, dist (V i) (V (i.succAbove j)) ^ 2 =
        R ^ 2 * (2 + 2 * a * h - 2 * ⟪v, W j⟫) := by
      intro j
      rw [hscaled_dist, norm_sub_sq_real, hYnorm, hYnorm, hface_inner]
      ring
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, inner_sum]
    ring
  exact ⟨⟨a, h, ha, hale, hh, hhle, n, hn, v, hvn, hvnorm,
    W, hWn, hWnorm, hWinj, hray, hAlt, hEdge⟩⟩

theorem circumcenter_vertex_edge_bound {V : Config} {m : PlaneModel V}
    {R : ℝ} (hR : 0 < R) {i : Fin 4} (c : CircumcenterVertexCoordinates V m R i) :
    2 * kappa * R * m.slack i (V i) < ∑ j, dist (V i) (V j) ^ 2 := by
  have hscalar : 2 * kappa * (c.a + c.h) <
      6 + 6 * c.a * c.h - 2 * ⟪c.horizontal, ∑ j, c.circle j⟫ := by
    by_cases hv : c.horizontal = 0
    · have ha1 : c.a = 1 := by
        have hn := c.horizontal_norm_sq
        rw [hv, norm_zero] at hn
        nlinarith [c.a_pos]
      rw [hv, inner_zero_left, ha1]
      have hh : 0 < 1 + c.h := by linarith [c.h_pos]
      nlinarith [mul_pos (sub_pos.mpr kappa_lt_three) hh]
    · have hh0 : 0 ≤ 1 - c.h ^ 2 := by nlinarith [c.h_pos, c.h_le_one]
      have ha0 : 0 ≤ 1 - c.a ^ 2 := by nlinarith [c.a_pos, c.a_le_one]
      have hcircle : ∀ j, ‖c.circle j‖ = Real.sqrt (1 - c.h ^ 2) := by
        intro j
        have := c.circle_norm_sq j
        nlinarith [Real.sq_sqrt hh0, Real.sqrt_nonneg (1 - c.h ^ 2), norm_nonneg (c.circle j)]
      have hp := planar_circle_ray_bound c.axis c.horizontal c.circle
        (Real.sqrt (1 - c.h ^ 2)) (c.h / c.a) c.axis_norm hv
        c.horizontal_orthogonal (Real.sqrt_nonneg _) hcircle c.circle_orthogonal
        c.circle_injective (div_pos c.h_pos c.a_pos) c.ray_in_triangle
      have hprod : ‖c.horizontal‖ * Real.sqrt (1 - c.h ^ 2) =
          Real.sqrt ((1 - c.a ^ 2) * (1 - c.h ^ 2)) := by
        have hleft : 0 ≤ ‖c.horizontal‖ * Real.sqrt (1 - c.h ^ 2) := by positivity
        have hright := Real.sqrt_nonneg ((1 - c.a ^ 2) * (1 - c.h ^ 2))
        have hsquare : (‖c.horizontal‖ * Real.sqrt (1 - c.h ^ 2)) ^ 2 =
            (Real.sqrt ((1 - c.a ^ 2) * (1 - c.h ^ 2))) ^ 2 := by
          rw [mul_pow, c.horizontal_norm_sq, Real.sq_sqrt hh0,
            Real.sq_sqrt (mul_nonneg ha0 hh0)]
        nlinarith
      rw [hprod] at hp
      have hs := circumcenter_scalar c.a_pos.le c.a_le_one c.h_pos.le c.h_le_one
      linarith
  rw [c.altitude_eq, c.edge_sum_eq]
  calc
    2 * kappa * R * (R * (c.a + c.h)) = R ^ 2 * (2 * kappa * (c.a + c.h)) := by ring
    _ < R ^ 2 *
        (6 + 6 * c.a * c.h - 2 * ⟪c.horizontal, ∑ j, c.circle j⟫) :=
      mul_lt_mul_of_pos_left hscalar (sq_pos_of_pos hR)

def sphereDual (V : Config) (C : E3) (R : ℝ) : Config :=
  fun i => R⁻¹ • (C - V i)

lemma sphereDual_norm (V : Config) (C : E3) {R : ℝ} (hR : 0 < R)
    (hcircle : ∀ i, dist C (V i) = R) (i : Fin 4) :
    ‖sphereDual V C R i‖ = 1 := by
  have hi : ‖C - V i‖ = R := by simpa [dist_eq_norm] using hcircle i
  rw [sphereDual, norm_smul, hi, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ (ne_of_gt hR)]

lemma sphereDual_vertex_formula (V : Config) (C : E3) {R : ℝ} (hR : 0 < R)
    (hcircle : ∀ i, dist C (V i) = R) (i : Fin 4) :
    dualValue V (sphereDual V C R) (V i) =
      (∑ j, dist (V i) (V j) ^ 2) / (2 * R) := by
  rw [dualValue, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hi : ‖C - V i‖ = R := by simpa [dist_eq_norm] using hcircle i
  have hj : ‖C - V j‖ = R := by simpa [dist_eq_norm] using hcircle j
  have hdist := norm_sub_sq_real (C - V i) (C - V j)
  have hsub : (C - V i) - (C - V j) = -(V i - V j) := by abel
  rw [hsub, norm_neg, hi, hj] at hdist
  have hdot : ⟪V i - V j, C - V j⟫ = ‖V i - V j‖ ^ 2 / 2 := by
    have heq : V i - V j = (C - V j) - (C - V i) := by abel
    conv_lhs => rw [heq]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hj]
    nlinarith
  rw [sphereDual, real_inner_smul_right, hdot, dist_eq_norm]
  field_simp [ne_of_gt hR]

lemma PlaneModel.functional_vertex {V : Config} (m : PlaneModel V) (i : Fin 4) :
    m.functional (V i) = m.slack i (V i) := by
  apply Finset.sum_eq_single i
  · intro j _ hji
    exact m.vertex_slack_eq_zero (Ne.symm hji)
  · simp

theorem four_support_plane_strict (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 4) (P : E3) (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P < vertexSum V P := by
  let m := geometricPlaneModel V hV
  let R := enclosingRadius V s.center
  have hR : 0 < R := enclosingRadius_pos V hV s.center
  have hall : s.indices = Finset.univ := s.indices.eq_univ_of_card (by simpa using hcard)
  have hcircle : ∀ i, dist s.center (V i) = R := by
    intro i
    exact s.boundary i ((s.mem_indices i).mp (by rw [hall]; simp))
  apply strict_plane_bound_of_strict_vertex_dual m (sphereDual V s.center R)
    (fun i => (sphereDual_norm V s.center hR hcircle i).le) ?_ hP
  intro i
  obtain ⟨c⟩ := four_support_vertex_coordinates V hV s hcard m i
  have h := circumcenter_vertex_edge_bound hR c
  rw [m.functional_vertex i, sphereDual_vertex_formula V s.center hR hcircle i]
  apply (lt_div_iff₀ (by positivity : 0 < 2 * R)).mpr
  nlinarith

end ShieldsKazarinoff
