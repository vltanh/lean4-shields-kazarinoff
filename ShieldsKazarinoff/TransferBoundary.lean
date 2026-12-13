import ShieldsKazarinoff.TransferProjection
import ShieldsKazarinoff.TransferTriangle

/-!
# Boundary and degeneracy ingredients

Uncompiled source draft. The geometric coordinate reduction to the scalar
Gram obstruction is written out below. T02 is in `TransferTriangle`; T03 is in
`TransferCoplanar`; the edge estimates formerly labelled T04 also have
explicit proof scripts.

All statements use actual convex hulls, segments, and metric distances.
-/

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

def InteriorAtZero (V : Config) : Prop :=
  ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, w i • V i) = 0

def FacetAtZero (V : Config) : Prop :=
  ∃ i : Fin 4, ∃ w : Fin 4 → ℝ, w i = 0 ∧
    (∀ j, j ≠ i → 0 < w j) ∧ (∑ j, w j) = 1 ∧
    (∑ j, w j • V j) = 0

/-- A permutation records an ordered edge and its two opposite vertices. -/
def EdgeAtZero (V : Config) : Prop :=
  ∃ e : Equiv.Perm (Fin 4), (0 : E3) ∈ segment ℝ (V (e 0)) (V (e 1))

def reindex (V : Config) (e : Equiv.Perm (Fin 4)) : Config := V ∘ e

lemma faceVertices_reindex (V : Config) (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    faceVertices (reindex V e) i = faceVertices V (e i) := by
  ext X
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, fun h => hj (e.injective h), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨e.symm j, ?_, ?_⟩
    · intro h
      apply hj
      simpa using congrArg e h
    · simp [reindex]

lemma closedFace_reindex (V : Config) (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    closedFace (reindex V e) i = closedFace V (e i) := by
  simp only [closedFace, faceVertices_reindex]

lemma vertexSum_reindex (V : Config) (e : Equiv.Perm (Fin 4)) (P : E3) :
    vertexSum (reindex V e) P = vertexSum V P := by
  exact Equiv.sum_comp e (fun j => dist P (V j))

lemma closedFaceSum_reindex (V : Config) (e : Equiv.Perm (Fin 4)) (P : E3) :
    closedFaceSum (reindex V e) P = closedFaceSum V P := by
  simp only [closedFaceSum, closedFace_reindex]
  exact Equiv.sum_comp e (fun j => Metric.infDist P (closedFace V j))

lemma nondegenerate_reindex {V : Config} (hV : Nondegenerate V)
    (e : Equiv.Perm (Fin 4)) : Nondegenerate (reindex V e) :=
  AffineIndependent.comp_embedding e.toEmbedding hV

lemma zero_mem_triangleHull_of_segment (A B E : E3)
    (hzero : (0 : E3) ∈ segment ℝ A B) : (0 : E3) ∈ triangleHull A B E := by
  have hA : A ∈ triangleHull A B E :=
    subset_convexHull ℝ _ (by simp)
  have hB : B ∈ triangleHull A B E :=
    subset_convexHull ℝ _ (by simp)
  exact (convex_convexHull ℝ _).segment_subset hA hB hzero

/-- On the edge `01`, faces `2` and `3` have zero distance.  Any point
common to faces `0` and `1` supplies two comparison segments. -/
lemma edge_closedFaceSum_le_segments (V : Config)
    (hzero : (0 : E3) ∈ segment ℝ (V 0) (V 1)) (E : E3)
    (hE0 : E ∈ closedFace V 0) (hE1 : E ∈ closedFace V 1) :
    closedFaceSum V 0 ≤ segmentDistance (V 0) E + segmentDistance (V 1) E := by
  have h02 : V 0 ∈ closedFace V 2 := vertex_mem_closedFace V (by norm_num)
  have h12 : V 1 ∈ closedFace V 2 := vertex_mem_closedFace V (by norm_num)
  have h03 : V 0 ∈ closedFace V 3 := vertex_mem_closedFace V (by norm_num)
  have h13 : V 1 ∈ closedFace V 3 := vertex_mem_closedFace V (by norm_num)
  have hz2 : Metric.infDist 0 (closedFace V 2) = 0 :=
    Metric.infDist_zero_of_mem
      ((convex_convexHull ℝ _).segment_subset h02 h12 hzero)
  have hz3 : Metric.infDist 0 (closedFace V 3) = 0 :=
    Metric.infDist_zero_of_mem
      ((convex_convexHull ℝ _).segment_subset h03 h13 hzero)
  have hface0 : Metric.infDist 0 (closedFace V 0) ≤ segmentDistance (V 1) E := by
    apply Metric.infDist_le_infDist_of_subset
    · exact (convex_convexHull ℝ _).segment_subset
        (vertex_mem_closedFace V (by norm_num)) hE0
    · exact ⟨V 1, left_mem_segment ℝ _ _⟩
  have hface1 : Metric.infDist 0 (closedFace V 1) ≤ segmentDistance (V 0) E := by
    apply Metric.infDist_le_infDist_of_subset
    · exact (convex_convexHull ℝ _).segment_subset
        (vertex_mem_closedFace V (by norm_num)) hE1
    · exact ⟨V 0, left_mem_segment ℝ _ _⟩
  have hsum : closedFaceSum V 0 =
      Metric.infDist 0 (closedFace V 0) + Metric.infDist 0 (closedFace V 1) := by
    simp [closedFaceSum, Fin.sum_univ_succ, hz2, hz3]
  rw [hsum]
  linarith

lemma edge_weighted_comparison (V : Config)
    (hzero : (0 : E3) ∈ segment ℝ (V 0) (V 1)) (E : E3)
    (hE0 : E ∈ closedFace V 0) (hE1 : E ∈ closedFace V 1) :
    kappa * closedFaceSum V 0 ≤ ‖V 0‖ + ‖V 1‖ + 2 * ‖E‖ := by
  have htriangle := weighted_triangle_special (V 0) (V 1) E
    (zero_mem_triangleHull_of_segment (V 0) (V 1) E hzero)
  have hab : segmentDistance (V 0) (V 1) = 0 :=
    Metric.infDist_zero_of_mem hzero
  rw [hab, mul_zero, zero_add] at htriangle
  exact (mul_le_mul_of_nonneg_left
    (edge_closedFaceSum_le_segments V hzero E hE0 hE1) kappa_pos.le).trans htriangle

/-- The two geometric estimates on an ordered edge, before their purely
scalar combination.  This includes the endpoints of the edge.

Apply `weighted_triangle_special` with third vertex `V 2`, then `V 3`,
then their midpoint.  A face contains its comparison segment, so the
corresponding `infDist` is no larger.  The midpoint norm identity is
`4*‖(C+D)/2‖² = s² - ‖C-D‖² + (‖C‖-‖D‖)²`.
-/
theorem edge_deficit_max (V : Config)
    (hzero : (0 : E3) ∈ segment ℝ (V 0) (V 1)) :
    max (|‖V 2‖ - ‖V 3‖|)
      (‖V 2‖ + ‖V 3‖ - Real.sqrt
        ((‖V 2‖ + ‖V 3‖) ^ 2 - ‖V 2 - V 3‖ ^ 2 +
          |‖V 2‖ - ‖V 3‖| ^ 2)) ≤
      vertexSum V 0 - kappa * closedFaceSum V 0 := by
  have h20 : V 2 ∈ closedFace V 0 := vertex_mem_closedFace V (by norm_num)
  have h21 : V 2 ∈ closedFace V 1 := vertex_mem_closedFace V (by norm_num)
  have h30 : V 3 ∈ closedFace V 0 := vertex_mem_closedFace V (by norm_num)
  have h31 : V 3 ∈ closedFace V 1 := vertex_mem_closedFace V (by norm_num)
  have hC := edge_weighted_comparison V hzero (V 2) h20 h21
  have hD := edge_weighted_comparison V hzero (V 3) h30 h31
  have hR : vertexSum V 0 = ‖V 0‖ + ‖V 1‖ + ‖V 2‖ + ‖V 3‖ := by
    simp [vertexSum, Fin.sum_univ_succ] <;> ring
  have habs : |‖V 2‖ - ‖V 3‖| ≤
      vertexSum V 0 - kappa * closedFaceSum V 0 := by
    apply abs_le.mpr
    constructor <;> linarith
  let E : E3 := midpoint ℝ (V 2) (V 3)
  have hE0 : E ∈ closedFace V 0 :=
    (convex_convexHull ℝ _).midpoint_mem h20 h30
  have hE1 : E ∈ closedFace V 1 :=
    (convex_convexHull ℝ _).midpoint_mem h21 h31
  have hE := edge_weighted_comparison V hzero E hE0 hE1
  have hmidnorm : 2 * ‖E‖ = ‖V 2 + V 3‖ := by
    dsimp [E]
    rw [midpoint_eq_smul_add, norm_smul]
    norm_num
  have hrad : (‖V 2‖ + ‖V 3‖) ^ 2 - ‖V 2 - V 3‖ ^ 2 +
      |‖V 2‖ - ‖V 3‖| ^ 2 = ‖V 2 + V 3‖ ^ 2 := by
    rw [sq_abs]
    nlinarith [norm_add_sq_real (V 2) (V 3), norm_sub_sq_real (V 2) (V 3)]
  have hmid : ‖V 2‖ + ‖V 3‖ - Real.sqrt
      ((‖V 2‖ + ‖V 3‖) ^ 2 - ‖V 2 - V 3‖ ^ 2 +
        |‖V 2‖ - ‖V 3‖| ^ 2) ≤
      vertexSum V 0 - kappa * closedFaceSum V 0 := by
    rw [hrad, Real.sqrt_sq (norm_nonneg _)]
    linarith
  exact max_le habs hmid

theorem edge_quantitative_bound (V : Config)
    (hzero : (0 : E3) ∈ segment ℝ (V 0) (V 1))
    (hs : 0 < ‖V 2‖ + ‖V 3‖) :
    ‖V 2 - V 3‖ ^ 2 / (2 * (‖V 2‖ + ‖V 3‖)) ≤
      vertexSum V 0 - kappa * closedFaceSum V 0 := by
  exact (edge_remainder_scalar (‖V 2‖ + ‖V 3‖) ‖V 2 - V 3‖
    |‖V 2‖ - ‖V 3‖| hs (norm_nonneg _) (norm_sub_le _ _) (abs_nonneg _)).trans
    (edge_deficit_max V hzero)

theorem edge_ordered_strict (V : Config)
    (hzero : (0 : E3) ∈ segment ℝ (V 0) (V 1))
    (h23 : V 2 ≠ V 3) : kappa * closedFaceSum V 0 < vertexSum V 0 := by
  have hb : 0 < ‖V 2 - V 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h23)
  have hs : 0 < ‖V 2‖ + ‖V 3‖ := hb.trans_le (norm_sub_le _ _)
  have hgap := edge_quantitative_bound V hzero hs
  have hpos := edge_remainder_scalar_pos (‖V 2‖ + ‖V 3‖) ‖V 2 - V 3‖ hs hb
  linarith

theorem edge_closed_strict (V : Config) (hV : Nondegenerate V)
    (hzero : EdgeAtZero V) : kappa * closedFaceSum V 0 < vertexSum V 0 := by
  obtain ⟨e, he⟩ := hzero
  have h23 : (reindex V e) 2 ≠ (reindex V e) 3 := by
    intro h
    have hindices := e.injective (hV.injective h)
    norm_num at hindices
  have h := edge_ordered_strict (reindex V e) he h23
  simpa only [closedFaceSum_reindex, vertexSum_reindex] using h

/-- Raw scalar data obtained by the orthogonal decomposition in the Gram
lemma.  These are necessary geometric equations, not a transfer conclusion.
-/
structure GramObstructionData where
  g11 g12 g22 L v1 v2 y1 y2 z1 z2 τ : ℝ
  det_pos : 0 < g11 * g22 - g12 ^ 2
  L_pos : 0 < L
  v1_pos : 0 < v1
  v2_pos : 0 < v2
  y1_pos : 0 < y1
  y2_pos : 0 < y2
  y_sum : y1 + y2 = 1
  z_sum : z1 + z2 < 1
  tau_nonneg : 0 ≤ τ
  row1 : g11 * z1 + g12 * z2 =
    g11 * y1 + g12 * y2 + L * v1 * (v1 * y1 + v2 * y2) + τ
  row2 : g12 * z1 + g22 * z2 =
    g12 * y1 + g22 * y2 + L * v2 * (v1 * y1 + v2 * y2) + τ
  bound1 : g11 * z1 + g12 * z2 < g11
  bound2 : g12 * z1 + g22 * z2 < g22

theorem GramObstructionData.false (d : GramObstructionData) : False :=
  gram_obstruction_scalar d.g11 d.g12 d.g22 d.L d.v1 d.v2
    d.y1 d.y2 d.z1 d.z2 d.τ d.det_pos d.L_pos d.v1_pos d.v2_pos
    d.y1_pos d.y2_pos d.y_sum d.z_sum d.tau_nonneg
    d.row1 d.row2 d.bound1 d.bound2

/-- Boundary-valid geometric reduction.  Here the vertex order is
`(A,B,C,D)`, the observation point is zero, and the foot on `BCD` is in
the open edge `CD`.  Zero coefficients in the enclosing convex
representation are allowed, except that the coefficients at `A` and `B`
must have positive sum.

The coordinate construction used below is:
translate `B` to zero; set `a=A-B`, `p=-B`, `L=‖a‖²`,
`s=-inner (C-B) a/L`, `t=-inner (D-B) a/L`,
`b=C-B+s•a`, `d=D-B+t•a`.
Full feet on `ABC,ABD` give `s,t>0` and the two strict Gram bounds.
Affine independence gives the positive Gram determinant.  Projection
optimality on `BCD` gives the two row equations and `τ≥0`.
-/
theorem boundary_gram_reduction (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0) (hw01 : 0 < w 0 + w 1)
    (p0 : FaceProjection V 0) (p2 : FaceProjection V 2) (p3 : FaceProjection V 3)
    (hline : ⟪V 1, V 0 - V 1⟫_ℝ = 0)
    (h01 : p0.coeff 1 = 0) (h02 : 0 < p0.coeff 2) (h03 : 0 < p0.coeff 3)
    (hfull2 : ∀ j, j ≠ 2 → 0 < p2.coeff j)
    (hfull3 : ∀ j, j ≠ 3 → 0 < p3.coeff j) :
    Nonempty GramObstructionData := by
  let a : E3 := V 0 - V 1
  let p : E3 := -V 1
  let s : ℝ := p3.coeff 0 / p3.coeff 2
  let t : ℝ := p2.coeff 0 / p2.coeff 3
  let b : E3 := (V 2 - V 1) + s • a
  let d : E3 := (V 3 - V 1) + t • a
  let L : ℝ := ‖a‖ ^ 2
  let g11 : ℝ := ‖b‖ ^ 2
  let g12 : ℝ := ⟪b, d⟫_ℝ
  let g22 : ℝ := ‖d‖ ^ 2
  let y : ℝ := p0.coeff 2
  let z : ℝ := p0.coeff 3
  let σ : ℝ := s * y + t * z
  let τ : ℝ := ⟪p0.foot, V 1⟫_ℝ - p0.height ^ 2
  have hs : 0 < s := div_pos (hfull3 0 (by decide)) (hfull3 2 (by decide))
  have ht : 0 < t := div_pos (hfull2 0 (by decide)) (hfull2 3 (by decide))
  have hγ : 0 < p3.coeff 2 := hfull3 2 (by decide)
  have hδ : 0 < p2.coeff 3 := hfull2 3 (by decide)
  have hs_eq : p3.coeff 2 * s = p3.coeff 0 := by
    dsimp [s]
    field_simp [ne_of_gt hγ]
    <;> ring
  have ht_eq : p2.coeff 3 * t = p2.coeff 0 := by
    dsimp [t]
    field_simp [ne_of_gt hδ]
    <;> ring
  have hs3 : p3.coeff 0 + p3.coeff 1 + p3.coeff 2 = 1 := by
    simpa [Fin.sum_univ_succ, p3.diagonal, add_assoc] using p3.sum_eq_one
  have hs2 : p2.coeff 0 + p2.coeff 1 + p2.coeff 3 = 1 := by
    simpa [Fin.sum_univ_succ, p2.diagonal, add_assoc] using p2.sum_eq_one
  have hγlt : p3.coeff 2 < 1 := by
    linarith [hfull3 0 (by decide), hfull3 1 (by decide)]
  have hδlt : p2.coeff 3 < 1 := by
    linarith [hfull2 0 (by decide), hfull2 1 (by decide)]
  have hf3 : p3.foot = V 1 + p3.coeff 2 • b := by
    calc
      p3.foot = V 1 + p3.coeff 0 • a + p3.coeff 2 • (V 2 - V 1) := by
        dsimp [FaceProjection.foot, a]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, p3.diagonal, zero_smul, add_zero]
        rw [show p3.coeff 1 = 1 - p3.coeff 0 - p3.coeff 2 by linarith]
        module
      _ = V 1 + p3.coeff 2 • b := by
        dsimp [b]
        rw [smul_add, smul_smul, hs_eq]
        module
  have hf2 : p2.foot = V 1 + p2.coeff 3 • d := by
    calc
      p2.foot = V 1 + p2.coeff 0 • a + p2.coeff 3 • (V 3 - V 1) := by
        dsimp [FaceProjection.foot, a]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, p2.diagonal, zero_smul, zero_add, add_zero]
        rw [show p2.coeff 1 = 1 - p2.coeff 0 - p2.coeff 3 by linarith]
        module
      _ = V 1 + p2.coeff 3 • d := by
        dsimp [d]
        rw [smul_add, smul_smul, ht_eq]
        module
  change ⟪V 1, a⟫_ℝ = 0 at hline
  have hpa : ⟪p, a⟫_ℝ = 0 := by
    dsimp [p]
    rw [inner_neg_left, hline, neg_zero]
  have h3a : ⟪p3.foot, a⟫_ℝ = 0 := by
    dsimp [a]
    rw [inner_sub_right, p3.inner_eq_of_pos (hfull3 0 (by decide)),
      p3.inner_eq_of_pos (hfull3 1 (by decide)), sub_self]
  have h2a : ⟪p2.foot, a⟫_ℝ = 0 := by
    dsimp [a]
    rw [inner_sub_right, p2.inner_eq_of_pos (hfull2 0 (by decide)),
      p2.inner_eq_of_pos (hfull2 1 (by decide)), sub_self]
  have hba : ⟪b, a⟫_ℝ = 0 := by
    have h := h3a
    rw [hf3, inner_add_left, real_inner_smul_left, hline, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hγ)
  have hda : ⟪d, a⟫_ℝ = 0 := by
    have h := h2a
    rw [hf2, inner_add_left, real_inner_smul_left, hline, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hδ)
  have hab : ⟪a, b⟫_ℝ = 0 := (real_inner_comm b a).trans hba
  have had : ⟪a, d⟫_ℝ = 0 := (real_inner_comm d a).trans hda
  have hdb : ⟪d, b⟫_ℝ = g12 := real_inner_comm b d
  have h3b : ⟪p3.foot, b⟫_ℝ = 0 := by
    dsimp [b]
    rw [inner_add_right, inner_sub_right, real_inner_smul_right,
      p3.inner_eq_of_pos (hfull3 2 (by decide)),
      p3.inner_eq_of_pos (hfull3 1 (by decide)), h3a]
    ring
  have h2d : ⟪p2.foot, d⟫_ℝ = 0 := by
    dsimp [d]
    rw [inner_add_right, inner_sub_right, real_inner_smul_right,
      p2.inner_eq_of_pos (hfull2 3 (by decide)),
      p2.inner_eq_of_pos (hfull2 1 (by decide)), h2a]
    ring
  have hpb3 : ⟪p, b⟫_ℝ = p3.coeff 2 * g11 := by
    rw [hf3, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h3b
    dsimp [p, g11]
    rw [inner_neg_left]
    linarith only [h3b]
  have hpd2 : ⟪p, d⟫_ℝ = p2.coeff 3 * g22 := by
    rw [hf2, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2d
    dsimp [p, g22]
    rw [inner_neg_left]
    linarith only [h2d]
  have hind (R S T : ℝ) (h : R • a + S • b + T • d = 0) :
      R = 0 ∧ S = 0 ∧ T = 0 := by
    let f : Fin 4 → ℝ := ![R + s * S + t * T, -(R + s * S + t * T + S + T), S, T]
    have hfs : (∑ i, f i) = 0 := by simp [f, Fin.sum_univ_succ]; ring
    have hfv : (∑ i, f i • V i) = 0 := by
      calc
        _ = R • a + S • b + T • d := by
          dsimp [f, a, b, d]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
            Matrix.cons_val_zero, Matrix.cons_val_succ]
          module
        _ = 0 := h
    have hf := (nondegenerate_iff V).mp hV f hfs hfv
    have hS : S = 0 := by simpa [f] using hf 2
    have hT : T = 0 := by simpa [f] using hf 3
    have hR : R = 0 := by simpa [f, hS, hT] using hf 0
    exact ⟨hR, hS, hT⟩
  have ha0 : a ≠ 0 := by
    intro hz
    have h := hind 1 0 0 (by simp [hz])
    norm_num at h
  have hb0 : b ≠ 0 := by
    intro hz
    have h := hind 0 1 0 (by simp [hz])
    norm_num at h
  have hd0 : d ≠ 0 := by
    intro hz
    have h := hind 0 0 1 (by simp [hz])
    norm_num at h
  have hL : 0 < L := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hg11 : 0 < g11 := sq_pos_of_pos (norm_pos_iff.mpr hb0)
  have hg22 : 0 < g22 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
  have hdet : 0 < g11 * g22 - g12 ^ 2 := by
    let r : E3 := g11 • d - g12 • b
    have hr : r ≠ 0 := by
      intro hr0
      have hh := hind 0 (-g12) g11 (by
        calc
          _ = r := by dsimp [r]; module
          _ = 0 := hr0)
      linarith [hh.2.2]
    have hnorm : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
    have hid : ‖r‖ ^ 2 = g11 * (g11 * g22 - g12 ^ 2) := by
      dsimp [r]
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hdb]
      change g11 ^ 2 * g22 - 2 * (g11 * (g12 * g12)) + g12 ^ 2 * g11 = _
      ring
    rw [hid] at hnorm
    exact (mul_pos_iff_of_pos_left hg11).mp hnorm
  have hws' : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hws
  let χ : ℝ := w 0 - s * w 2 - t * w 3
  have hpdecomp : p = χ • a + w 2 • b + w 3 • d := by
    have hcomb : χ • a + w 2 • b + w 3 • d = p + ∑ i, w i • V i := by
      dsimp [χ, p, a, b, d]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rw [show w 1 = 1 - w 0 - w 2 - w 3 by linarith]
      module
    rw [hwV, add_zero] at hcomb
    exact hcomb.symm
  have hχ : χ = 0 := by
    have h := congrArg (fun u : E3 => ⟪u, a⟫_ℝ) hpdecomp
    simp only [inner_add_left, real_inner_smul_left, hpa, hba, hda,
      real_inner_self_eq_norm_sq, mul_zero, add_zero] at h
    have hp : χ * L = 0 := by dsimp [L]; linarith only [h]
    exact (mul_eq_zero.mp hp).resolve_right (ne_of_gt hL)
  have hpvec : p = w 2 • b + w 3 • d := by
    simpa [hχ] using hpdecomp
  have hpb : ⟪p, b⟫_ℝ = g11 * w 2 + g12 * w 3 := by
    rw [hpvec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hdb]
    dsimp [g11]
    ring
  have hpd : ⟪p, d⟫_ℝ = g12 * w 2 + g22 * w 3 := by
    rw [hpvec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp [g12, g22]
    ring
  have hys : y + z = 1 := by
    have h := p0.sum_eq_one
    simpa [Fin.sum_univ_succ, p0.diagonal, h01, y, z] using h
  have hf0 : p0.foot = -p + y • b + z • d - σ • a := by
    dsimp [FaceProjection.foot]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, p0.diagonal, h01,
      zero_smul, zero_add, add_zero]
    change y • V 2 + z • V 3 = _
    dsimp [p, b, d, σ, a]
    rw [show z = 1 - y by linarith]
    module
  have hfa : ⟪p0.foot, a⟫_ℝ = -σ * L := by
    rw [hf0]
    simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
      hpa, hba, hda, real_inner_self_eq_norm_sq, neg_zero, mul_zero, zero_add, zero_sub]
    dsimp [L]
    ring
  have hfb : ⟪p0.foot, b⟫_ℝ = -⟪p, b⟫_ℝ + g11 * y + g12 * z := by
    rw [hf0]
    simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
      hab, real_inner_self_eq_norm_sq, hdb, mul_zero, sub_zero]
    dsimp [g11]
    ring
  have hfd : ⟪p0.foot, d⟫_ℝ = -⟪p, d⟫_ℝ + g12 * y + g22 * z := by
    rw [hf0]
    simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
      had, real_inner_self_eq_norm_sq, mul_zero, sub_zero]
    dsimp [g12, g22]
    ring
  have hτ : 0 ≤ τ := sub_nonneg.mpr (p0.inner_lower (by decide : (1 : Fin 4) ≠ 0))
  have hrow1 : g11 * w 2 + g12 * w 3 = g11 * y + g12 * z + L * s * σ + τ := by
    have hC : ⟪p0.foot, V 2 - V 1⟫_ℝ = -τ := by
      rw [inner_sub_right, p0.inner_eq_of_pos h02]
      dsimp [τ]
      ring
    rw [show V 2 - V 1 = b - s • a by dsimp [b]; module,
      inner_sub_right, real_inner_smul_right, hfb, hfa, hpb] at hC
    nlinarith only [hC]
  have hrow2 : g12 * w 2 + g22 * w 3 = g12 * y + g22 * z + L * t * σ + τ := by
    have hD : ⟪p0.foot, V 3 - V 1⟫_ℝ = -τ := by
      rw [inner_sub_right, p0.inner_eq_of_pos h03]
      dsimp [τ]
      ring
    rw [show V 3 - V 1 = d - t • a by dsimp [d]; module,
      inner_sub_right, real_inner_smul_right, hfd, hfa, hpd] at hD
    nlinarith only [hD]
  have hbound1 : g11 * w 2 + g12 * w 3 < g11 := by
    rw [← hpb, hpb3]
    nlinarith [mul_pos (sub_pos.mpr hγlt) hg11]
  have hbound2 : g12 * w 2 + g22 * w 3 < g22 := by
    rw [← hpd, hpd2]
    nlinarith [mul_pos (sub_pos.mpr hδlt) hg22]
  refine ⟨{
    g11 := g11, g12 := g12, g22 := g22, L := L, v1 := s, v2 := t,
    y1 := y, y2 := z, z1 := w 2, z2 := w 3, τ := τ,
    det_pos := hdet, L_pos := hL, v1_pos := hs, v2_pos := ht,
    y1_pos := h02, y2_pos := h03, y_sum := hys,
    z_sum := by linarith only [hws', hw01], tau_nonneg := hτ,
    row1 := hrow1, row2 := hrow2, bound1 := hbound1, bound2 := hbound2 }⟩

theorem boundary_gram_obstruction (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0) (hw01 : 0 < w 0 + w 1)
    (p0 : FaceProjection V 0) (p2 : FaceProjection V 2) (p3 : FaceProjection V 3)
    (hline : ⟪V 1, V 0 - V 1⟫_ℝ = 0)
    (h01 : p0.coeff 1 = 0) (h02 : 0 < p0.coeff 2) (h03 : 0 < p0.coeff 3)
    (hfull2 : ∀ j, j ≠ 2 → 0 < p2.coeff j)
    (hfull3 : ∀ j, j ≠ 3 → 0 < p3.coeff j) : False := by
  obtain ⟨d⟩ := boundary_gram_reduction V hV w hw hws hwV hw01
    p0 p2 p3 hline h01 h02 h03 hfull2 hfull3
  exact d.false

end ShieldsKazarinoff
