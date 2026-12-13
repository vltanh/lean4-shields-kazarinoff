module

public import ShieldsKazarinoff.TransferStrata

/-!
# Closed-face bound for collapsed tetrahedra

An affine dependence produces enclosing faces with distinct omitted
indices. The proof allows repeated vertices and zero coefficients.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

/-- Move along an affine dependence until a coefficient first reaches zero.
This is the finite coefficient argument used in Carathéodory's theorem. -/
lemma barycentric_push_to_zero (V : Config) (w d : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hws : (∑ i, w i) = 1)
    (hwV : (∑ i, w i • V i) = 0)
    (hds : (∑ i, d i) = 0) (hdV : (∑ i, d i • V i) = 0)
    (hpos : ∃ i, 0 < d i) :
    ∃ (i : Fin 4) (q : Fin 4 → ℝ), 0 < d i ∧ q i = 0 ∧
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧ (∑ j, q j • V j) = 0 := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < d i)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => w j / d j) hS
  have hdi : 0 < d i := (Finset.mem_filter.mp hi).2
  let q : Fin 4 → ℝ := fun j => w j - w i / d i * d j
  have hqi : q i = 0 := by simp [q, ne_of_gt hdi]
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    by_cases hdj : 0 < d j
    · have hjS : j ∈ S := by simp [S, hdj]
      exact sub_nonneg.mpr ((le_div_iff₀ hdj).mp (hmin j hjS))
    · have hprod : w i / d i * d j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw i) hdi.le) (le_of_not_gt hdj)
      linarith [hw j]
  have hqs : (∑ j, q j) = 1 := by
    simp only [q, Finset.sum_sub_distrib, ← Finset.mul_sum, hws, hds, mul_zero, sub_zero]
  have hqV : (∑ j, q j • V j) = 0 := by
    simp only [q, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hwV, hdV, smul_zero, sub_zero]
  exact ⟨i, q, hdi, hqi, hq, hqs, hqV⟩

/-- Affine dependence gives two enclosing faces with distinct omitted
indices.  If their representations coincide, that representation already
has two zero coefficients and puts zero on their common edge. -/
lemma degenerate_two_enclosing_faces (V : Config) (hV : ¬ Nondegenerate V)
    (hzero : (0 : E3) ∈ carrier V) :
    ∃ i j : Fin 4, i ≠ j ∧ (0 : E3) ∈ closedFace V i ∧ 0 ∈ closedFace V j := by
  classical
  obtain ⟨w, hw, hws, hwV⟩ := carrier_barycentric hzero
  rw [nondegenerate_iff] at hV
  push Not at hV
  obtain ⟨d, hds, hdV, k, hdk⟩ := hV
  have hnonzero : ∃ k ∈ (Finset.univ : Finset (Fin 4)), d k ≠ 0 :=
    ⟨k, Finset.mem_univ k, hdk⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_pos_of_sum_zero_of_exists_nonzero d hds hnonzero
  obtain ⟨j₀, _, hj₀⟩ := exists_neg_of_sum_zero_of_exists_nonzero d hds hnonzero
  obtain ⟨i, q, hdi, hqi, hq, hqs, hqV⟩ :=
    barycentric_push_to_zero V w d hw hws hwV hds hdV ⟨i₀, hi₀⟩
  have hnds : (∑ k, -d k) = 0 := by simp [hds]
  have hndV : (∑ k, (-d k) • V k) = 0 := by
    simp only [neg_smul, Finset.sum_neg_distrib, hdV, neg_zero]
  obtain ⟨j, r, hndj, hrj, hr, hrs, hrV⟩ :=
    barycentric_push_to_zero V w (fun k => -d k) hw hws hwV hnds hndV
      ⟨j₀, by linarith⟩
  have hij : i ≠ j := by intro h; subst j; linarith
  have hfacei := mem_closedFace_of_barycentric V i q hq hqs hqi
  have hfacej := mem_closedFace_of_barycentric V j r hr hrs hrj
  rw [hqV] at hfacei
  rw [hrV] at hfacej
  exact ⟨i, j, hij, hfacei, hfacej⟩

/-- Normalize any nonnegative relation of positive total weight. -/
lemma zero_mem_triangleHull_of_relation (A B C : E3) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a + b + c)
    (hrel : a • A + b • B + c • C = 0) :
    (0 : E3) ∈ triangleHull A B C := by
  let L : ℝ := a + b + c
  let v : Fin 3 → E3 := ![A, B, C]
  let q : Fin 3 → ℝ := ![a / L, b / L, c / L]
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    fin_cases i <;> simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> exact div_nonneg (by assumption) hs.le
  have hqs : (∑ i, q i) = 1 := by
    rw [Fin.sum_univ_three]
    change a / L + b / L + c / L = 1
    rw [← add_div, ← add_div]
    exact div_self hs.ne'
  have hqV : (∑ i, q i • v i) = 0 := by
    have hscaled := congrArg (fun X : E3 => L⁻¹ • X) hrel
    simpa [q, v, Fin.sum_univ_three, smul_add, smul_smul,
      div_eq_mul_inv, mul_comm, add_assoc] using hscaled
  have hmem := mem_indexedHull_of_barycentric v Set.univ q hq hqs
    (fun i hi => (hi (Set.mem_univ i)).elim)
  rw [hqV] at hmem
  have hrange : v '' Set.univ = {A, B, C} := by
    ext X
    simp [v, or_comm, or_left_comm, or_assoc]
  rwa [hrange] at hmem

/-- Positive coefficients at the two third vertices allow their midpoint
to replace both vertices in an enclosing triangle with the common edge. -/
lemma midpoint_encloses_of_two_faces (V : Config)
    (q r : Fin 4 → ℝ) (hq : ∀ j, 0 ≤ q j) (hr : ∀ j, 0 ≤ r j)
    (hq2 : q 2 = 0) (hr3 : r 3 = 0)
    (hqV : (∑ j, q j • V j) = 0) (hrV : (∑ j, r j • V j) = 0)
    (hq3 : 0 < q 3) (hr2 : 0 < r 2) :
    (0 : E3) ∈ triangleHull (V 0) (V 1) (midpoint ℝ (V 2) (V 3)) := by
  let a : ℝ := q 0 / q 3 + r 0 / r 2
  let b : ℝ := q 1 / q 3 + r 1 / r 2
  have ha : 0 ≤ a := add_nonneg (div_nonneg (hq 0) hq3.le) (div_nonneg (hr 0) hr2.le)
  have hb : 0 ≤ b := add_nonneg (div_nonneg (hq 1) hq3.le) (div_nonneg (hr 1) hr2.le)
  have hqrel : (q 0 / q 3) • V 0 + (q 1 / q 3) • V 1 + V 3 = 0 := by
    have h := congrArg (fun X : E3 => (q 3)⁻¹ • X) hqV
    simpa [Fin.sum_univ_succ, hq2, smul_add, smul_smul,
      div_eq_mul_inv, mul_comm, ne_of_gt hq3, add_assoc] using h
  have hrrel : (r 0 / r 2) • V 0 + (r 1 / r 2) • V 1 + V 2 = 0 := by
    have h := congrArg (fun X : E3 => (r 2)⁻¹ • X) hrV
    simpa [Fin.sum_univ_succ, hr3, smul_add, smul_smul,
      div_eq_mul_inv, mul_comm, ne_of_gt hr2, add_assoc] using h
  have hmid : (2 : ℝ) • midpoint ℝ (V 2) (V 3) = V 2 + V 3 := by
    rw [midpoint_eq_smul_add, smul_smul]
    norm_num
  have hrel : a • V 0 + b • V 1 + (2 : ℝ) • midpoint ℝ (V 2) (V 3) = 0 := by
    rw [hmid]
    dsimp [a, b]
    simp only [add_smul]
    calc
      _ = ((q 0 / q 3) • V 0 + (q 1 / q 3) • V 1 + V 3) +
        ((r 0 / r 2) • V 0 + (r 1 / r 2) • V 1 + V 2) := by abel
      _ = 0 := by rw [hqrel, hrrel, add_zero]
  exact zero_mem_triangleHull_of_relation (V 0) (V 1) _ a b 2
    ha hb (by norm_num) (by linarith) hrel

lemma closed_bound_of_two_ordered_faces (V : Config)
    (h2 : (0 : E3) ∈ closedFace V 2) (h3 : (0 : E3) ∈ closedFace V 3) :
    kappa * closedFaceSum V 0 ≤ vertexSum V 0 := by
  obtain ⟨q, hq, hqs, hq2, hqV⟩ := closedFace_barycentric h2
  obtain ⟨r, hr, hrs, hr3, hrV⟩ := closedFace_barycentric h3
  have edge_case (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
      (hs : (∑ i, w i) = 1) (hw2 : w 2 = 0) (hw3 : w 3 = 0)
      (hwV : (∑ i, w i • V i) = 0) :
      kappa * closedFaceSum V 0 ≤ vertexSum V 0 := by
    have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_succ, hw2, hw3] using hs
    have hcomb : w 0 • V 0 + w 1 • V 1 = 0 := by
      simpa [Fin.sum_univ_succ, hw2, hw3] using hwV
    have hzero : (0 : E3) ∈ segment ℝ (V 0) (V 1) :=
      ⟨w 0, w 1, hw 0, hw 1, hsum, hcomb⟩
    have hgap := edge_deficit_max V hzero
    have hmax : 0 ≤ max |‖V 2‖ - ‖V 3‖|
        (‖V 2‖ + ‖V 3‖ - Real.sqrt
          ((‖V 2‖ + ‖V 3‖) ^ 2 - ‖V 2 - V 3‖ ^ 2 + |‖V 2‖ - ‖V 3‖| ^ 2)) :=
      (abs_nonneg _).trans (le_max_left _ _)
    linarith
  by_cases hq3 : q 3 = 0
  · exact edge_case q hq hqs hq2 hq3 hqV
  by_cases hr2 : r 2 = 0
  · exact edge_case r hr hrs hr2 hr3 hrV
  have hq3pos : 0 < q 3 := lt_of_le_of_ne (hq 3) (Ne.symm hq3)
  have hr2pos : 0 < r 2 := lt_of_le_of_ne (hr 2) (Ne.symm hr2)
  let E : E3 := midpoint ℝ (V 2) (V 3)
  have hzero := midpoint_encloses_of_two_faces V q r hq hr hq2 hr3 hqV hrV hq3pos hr2pos
  have htriangle := weighted_triangle_special (V 0) (V 1) E hzero
  have hE0 : E ∈ closedFace V 0 := (convex_convexHull ℝ _).midpoint_mem
    (vertex_mem_closedFace V (by norm_num)) (vertex_mem_closedFace V (by norm_num))
  have hE1 : E ∈ closedFace V 1 := (convex_convexHull ℝ _).midpoint_mem
    (vertex_mem_closedFace V (by norm_num)) (vertex_mem_closedFace V (by norm_num))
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
  have hH : closedFaceSum V 0 ≤ segmentDistance (V 0) E + segmentDistance (V 1) E := by
    have hz2 := Metric.infDist_zero_of_mem h2
    have hz3 := Metric.infDist_zero_of_mem h3
    have hsum : closedFaceSum V 0 =
        Metric.infDist 0 (closedFace V 0) + Metric.infDist 0 (closedFace V 1) := by
      simp [closedFaceSum, Fin.sum_univ_succ, hz2, hz3]
    rw [hsum]
    linarith
  have hHK := mul_le_mul_of_nonneg_left hH kappa_pos.le
  have hmidnorm : 2 * ‖E‖ = ‖V 2 + V 3‖ := by
    dsimp [E]
    rw [midpoint_eq_smul_add, norm_smul]
    norm_num [Real.norm_eq_abs]
    ring
  have hmidle : 2 * ‖E‖ ≤ ‖V 2‖ + ‖V 3‖ := by rw [hmidnorm]; exact norm_add_le _ _
  have hR : vertexSum V 0 = ‖V 0‖ + ‖V 1‖ + ‖V 2‖ + ‖V 3‖ := by
    simp [vertexSum, Fin.sum_univ_succ] <;> ring
  have hd : 0 ≤ segmentDistance (V 0) (V 1) := Metric.infDist_nonneg
  linarith

/-- Sharp closed-face bound for every collapsed four-point configuration. -/
theorem coplanar_closed_bound (V : Config) (hV : ¬ Nondegenerate V)
    (hzero : (0 : E3) ∈ carrier V) :
    kappa * closedFaceSum V 0 ≤ vertexSum V 0 := by
  obtain ⟨i, j, hij, hi, hj⟩ := degenerate_two_enclosing_faces V hV hzero
  obtain ⟨e, he2, he3⟩ := exists_perm_sending_pair (2 : Fin 4) 3 i j (by norm_num) hij
  have h2 : (0 : E3) ∈ closedFace (reindex V e) 2 := by rw [closedFace_reindex, he2]; exact hi
  have h3 : (0 : E3) ∈ closedFace (reindex V e) 3 := by rw [closedFace_reindex, he3]; exact hj
  simpa only [closedFaceSum_reindex, vertexSum_reindex] using
    closed_bound_of_two_ordered_faces (reindex V e) h2 h3

end ShieldsKazarinoff
