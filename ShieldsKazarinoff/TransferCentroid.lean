import ShieldsKazarinoff.TransferProjection

/-!
# A strict upper bound on the closed-face ratio

Two distinct points of a convex set give a strict average-distance bound.
Different radii are handled by the endpoint bounds; equal radii are handled
by the midpoint identity. Thus no equality theorem for a triangle norm is
needed. All scripts are uncompiled.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma two_infDist_lt_norm_add (K : Set E3) (hK : Convex ℝ K)
    (A B : E3) (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B) :
    2 * Metric.infDist 0 K < ‖A‖ + ‖B‖ := by
  have hdA : Metric.infDist 0 K ≤ ‖A‖ := by
    simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E3)) hA
  have hdB : Metric.infDist 0 K ≤ ‖B‖ := by
    simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E3)) hB
  by_cases hr : ‖A‖ = ‖B‖
  · let M := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
    have hM : M ∈ K := hK hA hB (by norm_num) (by norm_num) (by norm_num)
    have hdM : Metric.infDist 0 K ≤ ‖M‖ := by
      simpa only [dist_zero_left] using
        Metric.infDist_le_dist_of_mem (x := (0 : E3)) hM
    have hMsq : 4 * ‖M‖ ^ 2 = ‖A + B‖ ^ 2 := by
      dsimp [M]
      rw [← smul_add, norm_smul]
      norm_num
      ring
    have hadd := norm_add_sq_real A B
    have hsub := norm_sub_sq_real A B
    have hdiff : 0 < ‖A - B‖ ^ 2 := sq_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hAB))
    have hMlt : ‖M‖ < ‖A‖ := by
      nlinarith [norm_nonneg M, norm_nonneg A]
    linarith
  · by_contra hbad
    have hle := le_of_not_gt hbad
    apply hr
    linarith

lemma three_face_dist_lt_sum (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    3 * Metric.infDist 0 (closedFace V i) <
      ∑ j : Fin 3, ‖V (i.succAbove j)‖ := by
  have h0 := vertex_mem_closedFace V (Fin.succAbove_ne i (0 : Fin 3))
  have h1 := vertex_mem_closedFace V (Fin.succAbove_ne i (1 : Fin 3))
  have h2 := vertex_mem_closedFace V (Fin.succAbove_ne i (2 : Fin 3))
  have hne : V (i.succAbove 0) ≠ V (i.succAbove 1) := by
    intro heq
    have h01 : (0 : Fin 3) = 1 := Fin.succAbove_right_injective (hV.injective heq)
    norm_num at h01
  have hpair := two_infDist_lt_norm_add (closedFace V i) (convex_convexHull ℝ _)
    (V (i.succAbove 0)) (V (i.succAbove 1)) h0 h1 hne
  have hlast : Metric.infDist 0 (closedFace V i) ≤ ‖V (i.succAbove 2)‖ := by
    simpa only [dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : E3)) h2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  linarith

/-- The ratio is strictly below one for every nondegenerate configuration,
whether or not the origin lies in its convex hull. -/
theorem closedFaceSum_lt_vertexSum (V : Config) (hV : Nondegenerate V) :
    closedFaceSum V 0 < vertexSum V 0 := by
  have h (i : Fin 4) :
      3 * Metric.infDist 0 (closedFace V i) < vertexSum V 0 - ‖V i‖ := by
    have hs := three_face_dist_lt_sum V hV i
    have hsum : (∑ j : Fin 3, ‖V (i.succAbove j)‖) = vertexSum V 0 - ‖V i‖ := by
      have htotal := Fin.sum_univ_succAbove (fun j : Fin 4 => ‖V j‖) i
      simp only [vertexSum, dist_zero_left] at ⊢
      linarith
    rwa [hsum] at hs
  have hs : (∑ i : Fin 4, 3 * Metric.infDist 0 (closedFace V i)) <
      ∑ i : Fin 4, (vertexSum V 0 - ‖V i‖) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have hn : (∑ i : Fin 4, ‖V i‖) = vertexSum V 0 := by
    simp only [vertexSum, dist_zero_left]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hn] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change 3 * closedFaceSum V 0 < 4 * vertexSum V 0 - vertexSum V 0 at hs
  linarith

end ShieldsKazarinoff
