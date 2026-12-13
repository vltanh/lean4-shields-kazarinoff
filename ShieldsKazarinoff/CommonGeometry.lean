import ShieldsKazarinoff.Common

/-!
# Continuity and normalization of actual closed-face distances

All lemmas in this module have explicit proof scripts. They are uncompiled.
The Lipschitz argument works through convex coefficients, so it remains valid
when vertices collide or a tetrahedron becomes coplanar.
-/

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma mem_indexedHull_of_barycentric {ι : Type*} [Fintype ι]
    (V : ι → E3) (I : Set ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hz : ∀ i, i ∉ I → w i = 0) :
    (∑ i, w i • V i) ∈ convexHull ℝ (V '' I) := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => i ∈ I)
  have hw_sum : ∑ i ∈ S, w i = ∑ i, w i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    exact hz i (by simpa [S] using hi)
  have hv_sum : ∑ i ∈ S, w i • V i = ∑ i, w i • V i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    rw [hz i (by simpa [S] using hi), zero_smul]
  rw [← hv_sum]
  apply (convex_convexHull ℝ (V '' I)).sum_mem
  · exact fun i _ => hw i
  · exact hw_sum.trans hs
  · intro i hi
    apply subset_convexHull ℝ _
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

/-- A convex combination moves by at most the largest vertex displacement. -/
lemma convex_combination_dist_le (V W : Config) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) :
    dist (∑ i, w i • V i) (∑ i, w i • W i) ≤ dist V W := by
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    ‖∑ i, w i • (V i - W i)‖ ≤ ∑ i, ‖w i • (V i - W i)‖ :=
      norm_sum_le _ _
    _ = ∑ i, w i * dist (V i) (W i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (hw i), dist_eq_norm]
    _ ≤ ∑ i, w i * dist V W := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist V W i) (hw i)
    _ = dist V W := by rw [← Finset.sum_mul, hs, one_mul]

lemma indexedHull_infDist_le_add (I : Set (Fin 4)) (hI : I.Nonempty)
    (P : E3) (V W : Config) :
    Metric.infDist P (convexHull ℝ (V '' I)) ≤
      Metric.infDist P (convexHull ℝ (W '' I)) + dist V W := by
  have hWne : (convexHull ℝ (W '' I)).Nonempty := by
    rcases hI with ⟨i, hi⟩
    exact ⟨W i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
  obtain ⟨Q, hQ, hdist⟩ :=
    ((Set.toFinite I).image W).isCompact_convexHull ℝ |>.exists_infDist_eq_dist hWne P
  obtain ⟨w, hw, hs, hz, hcomb⟩ := indexedHull_barycentric W I hQ
  let Q' : E3 := ∑ i, w i • V i
  have hQ' : Q' ∈ convexHull ℝ (V '' I) :=
    mem_indexedHull_of_barycentric V I w hw hs hz
  have hmove : dist Q Q' ≤ dist V W := by
    rw [← hcomb, dist_comm]
    exact convex_combination_dist_le V W w hw hs
  calc
    Metric.infDist P (convexHull ℝ (V '' I)) ≤ dist P Q' :=
      Metric.infDist_le_dist_of_mem hQ'
    _ ≤ dist P Q + dist Q Q' := dist_triangle P Q Q'
    _ ≤ Metric.infDist P (convexHull ℝ (W '' I)) + dist V W := by
      rw [hdist]
      exact add_le_add_left hmove _

lemma lipschitz_indexedHull_infDist (I : Set (Fin 4)) (hI : I.Nonempty)
    (P : E3) :
    LipschitzWith 1 (fun V : Config => Metric.infDist P (convexHull ℝ (V '' I))) := by
  apply LipschitzWith.of_le_add_mul 1
  intro V W
  simpa using indexedHull_infDist_le_add I hI P V W

lemma continuous_carrier_infDist (P : E3) :
    Continuous (fun V : Config => Metric.infDist P (carrier V)) := by
  simpa [carrier] using
    (lipschitz_indexedHull_infDist Set.univ Set.univ_nonempty P).continuous

lemma continuous_closedFace_infDist (P : E3) (i : Fin 4) :
    Continuous (fun V : Config => Metric.infDist P (closedFace V i)) := by
  have hI : ({j : Fin 4 | j ≠ i} : Set (Fin 4)).Nonempty := by
    obtain ⟨j, hji⟩ := exists_ne i
    exact ⟨j, hji⟩
  exact (lipschitz_indexedHull_infDist {j | j ≠ i} hI P).continuous

lemma continuous_closedFaceSum (P : E3) :
    Continuous (fun V : Config => closedFaceSum V P) := by
  unfold closedFaceSum
  exact continuous_finsetSum _ fun i _ => continuous_closedFace_infDist P i

lemma continuous_vertexSum (P : E3) :
    Continuous (fun V : Config => vertexSum V P) := by
  unfold vertexSum
  fun_prop

def normalizedCarrier : Set Config :=
  {V | (0 : E3) ∈ carrier V ∧ vertexSum V 0 = 1}

lemma isCompact_normalizedCarrier : IsCompact normalizedCarrier := by
  have hcarrier : IsClosed {V : Config | (0 : E3) ∈ carrier V} := by
    have heq : {V : Config | (0 : E3) ∈ carrier V} =
        {V : Config | Metric.infDist 0 (carrier V) = 0} := by
      ext V
      exact (isCompact_carrier V).isClosed.mem_iff_infDist_zero
        ⟨V 0, vertex_mem_carrier V 0⟩
    rw [heq]
    exact isClosed_eq (continuous_carrier_infDist 0) continuous_const
  have hclosed : IsClosed normalizedCarrier :=
    hcarrier.inter (isClosed_eq (continuous_vertexSum 0) continuous_const)
  apply (isCompact_closedBall (0 : Config) 1).of_isClosed_subset hclosed
  intro V hV
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have hi : dist (0 : E3) (V i) ≤ vertexSum V 0 :=
    Finset.single_le_sum (fun j _ => dist_nonneg) (Finset.mem_univ i)
  simpa [hV.2, dist_comm] using hi

/-- The affine normalization is explicit, rather than an existential isometry. -/
def rescaleMap (a : ℝ) (P : E3) : E3 →ᵃ[ℝ] E3 where
  toFun X := a • (X - P)
  linear := a • LinearMap.id
  map_vadd' X v := by
    change a • ((v + X) - P) = a • v + a • (X - P)
    module

def rescaleConfig (a : ℝ) (P : E3) (V : Config) : Config :=
  fun i => rescaleMap a P (V i)

@[simp] lemma rescaleMap_apply (a : ℝ) (P X : E3) :
    rescaleMap a P X = a • (X - P) := rfl

@[simp] lemma rescaleMap_center (a : ℝ) (P : E3) :
    rescaleMap a P P = 0 := by simp

lemma rescaleMap_dist (a : ℝ) (ha : 0 ≤ a) (P X Y : E3) :
    dist (rescaleMap a P X) (rescaleMap a P Y) = a * dist X Y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : rescaleMap a P X - rescaleMap a P Y = a • (X - Y) := by
    simp only [rescaleMap_apply]
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg ha]

lemma carrier_rescale (a : ℝ) (P : E3) (V : Config) :
    carrier (rescaleConfig a P V) = rescaleMap a P '' carrier V := by
  rw [carrier, (rescaleMap a P).image_convexHull]
  congr 1
  exact Set.range_comp _ _

lemma closedFace_rescale (a : ℝ) (P : E3) (V : Config) (i : Fin 4) :
    closedFace (rescaleConfig a P V) i = rescaleMap a P '' closedFace V i := by
  rw [closedFace, (rescaleMap a P).image_convexHull]
  congr 1
  simp only [faceVertices, rescaleConfig, Set.image_image, Function.comp_def]

lemma infDist_rescale (a : ℝ) (ha : 0 ≤ a) (P Q : E3)
    (S : Set E3) (hS : IsCompact S) (hne : S.Nonempty) :
    Metric.infDist (rescaleMap a P Q) (rescaleMap a P '' S) =
      a * Metric.infDist Q S := by
  apply le_antisymm
  · obtain ⟨X, hX, hdist⟩ := hS.exists_infDist_eq_dist hne Q
    calc
      Metric.infDist (rescaleMap a P Q) (rescaleMap a P '' S) ≤
          dist (rescaleMap a P Q) (rescaleMap a P X) :=
        Metric.infDist_le_dist_of_mem ⟨X, hX, rfl⟩
      _ = a * Metric.infDist Q S := by rw [rescaleMap_dist a ha, hdist]
  · apply (Metric.le_infDist (hne.image (rescaleMap a P))).mpr
    rintro Y ⟨X, hX, rfl⟩
    rw [rescaleMap_dist a ha]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hX) ha

lemma closedFaceSum_rescale (a : ℝ) (ha : 0 ≤ a) (P Q : E3) (V : Config) :
    closedFaceSum (rescaleConfig a P V) (rescaleMap a P Q) =
      a * closedFaceSum V Q := by
  unfold closedFaceSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [closedFace_rescale]
  exact infDist_rescale a ha P Q _ (isCompact_closedFace V i) (closedFace_nonempty V i)

lemma vertexSum_rescale (a : ℝ) (ha : 0 ≤ a) (P Q : E3) (V : Config) :
    vertexSum (rescaleConfig a P V) (rescaleMap a P Q) = a * vertexSum V Q := by
  unfold vertexSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rescaleMap_dist a ha P Q (V i)

lemma nondegenerate_rescale (a : ℝ) (ha : a ≠ 0) (P : E3)
    (V : Config) (hV : Nondegenerate V) : Nondegenerate (rescaleConfig a P V) := by
  rw [nondegenerate_iff] at hV ⊢
  intro w hw hsum
  have hsum' : a • (∑ i, w i • V i) = 0 := by
    simpa [rescaleConfig, rescaleMap_apply, smul_sub, smul_smul,
      mul_comm, ← Finset.smul_sum, ← Finset.sum_smul, hw] using hsum
  exact hV w hw ((smul_eq_zero.mp hsum').resolve_left ha)

lemma vertexSum_pos (V : Config) (hV : Nondegenerate V) (P : E3) :
    0 < vertexSum V P := by
  have hneq : V 0 ≠ V 1 := by
    intro heq
    have h01 : (0 : Fin 4) = 1 := hV.injective heq
    norm_num at h01
  have hpos : 0 < dist P (V 0) + dist P (V 1) := by
    have hdist : 0 < dist (V 0) (V 1) := dist_pos.mpr hneq
    have htriangle := dist_triangle (V 0) P (V 1)
    rw [dist_comm (V 0) P] at htriangle
    linarith
  have hsum : dist P (V 0) + dist P (V 1) ≤ vertexSum V P := by
    dsimp [vertexSum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h2 := dist_nonneg (x := P) (y := V 2)
    have h3 := dist_nonneg (x := P) (y := V 3)
    linarith
  exact hpos.trans_le hsum

lemma normalize_mem (V : Config) (P : E3) (hP : P ∈ carrier V)
    (hR : 0 < vertexSum V P) :
    rescaleConfig (vertexSum V P)⁻¹ P V ∈ normalizedCarrier := by
  constructor
  · rw [carrier_rescale]
    exact ⟨P, hP, rescaleMap_center _ _⟩
  · have h := vertexSum_rescale (vertexSum V P)⁻¹ (inv_nonneg.mpr hR.le) P P V
    simpa [ne_of_gt hR] using h

end ShieldsKazarinoff
