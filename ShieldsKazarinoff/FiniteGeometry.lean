import ShieldsKazarinoff.CommonGeometry

/-!
# Closed faces of finite indexed configurations

All subsets are counted by vertex indices, including when different index
sets have the same convex hull. The definitions use actual closed convex
hulls. This is uncompiled source; no compiler or build has been run.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def indexedFace (V : ι → E) (S : Finset ι) : Set E :=
  convexHull ℝ (V '' (S : Set ι))

def faceDistance (V : ι → E) (P : E) (S : Finset ι) : ℝ :=
  Metric.infDist P (indexedFace V S)

def faceDistanceSum (V : ι → E) (P : E) (m : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard m, faceDistance V P S

def radiusSum (V : ι → E) (P : E) : ℝ := ∑ i, dist P (V i)

def closedFacet (V : ι → E) (i : ι) : Set E := indexedFace V (Finset.univ.erase i)

def facetDistanceSum (V : ι → E) (P : E) : ℝ :=
  ∑ i, faceDistance V P (Finset.univ.erase i)

def Encloses (V : ι → E) (P : E) : Prop := P ∈ convexHull ℝ (Set.range V)

lemma vertex_mem_indexedFace (V : ι → E) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    V i ∈ indexedFace V S := subset_convexHull ℝ _ ⟨i, hi, rfl⟩

lemma indexedFace_nonempty (V : ι → E) {S : Finset ι} (hS : S.Nonempty) :
    (indexedFace V S).Nonempty := by
  obtain ⟨i, hi⟩ := hS
  exact ⟨V i, vertex_mem_indexedFace V hi⟩

lemma indexedFace_compact (V : ι → E) (S : Finset ι) :
    IsCompact (indexedFace V S) := (S.finite_toSet.image V).isCompact_convexHull ℝ

lemma indexedFace_mono (V : ι → E) {S T : Finset ι} (h : S ⊆ T) :
    indexedFace V S ⊆ indexedFace V T := by
  apply convexHull_mono
  rintro X ⟨i, hi, rfl⟩
  exact ⟨i, h hi, rfl⟩

lemma faceDistance_nonneg (V : ι → E) (P : E) (S : Finset ι) :
    0 ≤ faceDistance V P S := Metric.infDist_nonneg

lemma faceDistance_le_vertex (V : ι → E) (P : E) {S : Finset ι} {i : ι}
    (hi : i ∈ S) : faceDistance V P S ≤ dist P (V i) :=
  Metric.infDist_le_dist_of_mem (vertex_mem_indexedFace V hi)

lemma faceDistance_antitone (V : ι → E) (P : E) {S T : Finset ι}
    (hS : S.Nonempty) (h : S ⊆ T) : faceDistance V P T ≤ faceDistance V P S :=
  Metric.infDist_le_infDist_of_subset (indexedFace_mono V h) (indexedFace_nonempty V hS)

@[simp] lemma indexedFace_singleton (V : ι → E) (i : ι) :
    indexedFace V {i} = {V i} := by simp [indexedFace]

@[simp] lemma faceDistance_singleton (V : ι → E) (P : E) (i : ι) :
    faceDistance V P {i} = dist P (V i) := by simp [faceDistance]

lemma indexedFace_pair (V : ι → E) (i j : ι) :
    indexedFace V {i, j} = segment ℝ (V i) (V j) := by
  simp only [indexedFace, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton]
  exact convexHull_pair _ _

lemma faceDistance_pair (V : ι → E) (P : E) (i j : ι) :
    faceDistance V P {i, j} = Metric.infDist P (segment ℝ (V i) (V j)) := by
  rw [faceDistance, indexedFace_pair]

lemma mem_indexedFace_of_weights (V : ι → E) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : (∑ i ∈ S, w i) = 1) :
    (∑ i ∈ S, w i • V i) ∈ indexedFace V S := by
  exact (convex_convexHull ℝ _).sum_mem hw hs
    (fun i hi => vertex_mem_indexedFace V hi)

lemma mem_indexedFace_of_barycentric (V : ι → E) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hz : ∀ i, i ∉ S → w i = 0) :
    (∑ i, w i • V i) ∈ indexedFace V S := by
  have hsum : (∑ i ∈ S, w i) = ∑ i, w i :=
    Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hz i hi)
  have hcomb : (∑ i ∈ S, w i • V i) = ∑ i, w i • V i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    rw [hz i hi, zero_smul]
  rw [← hcomb]
  exact mem_indexedFace_of_weights V S w (fun i _ => hw i) (hsum.trans hs)

lemma indexedFace_barycentric (V : ι → E) (S : Finset ι) {P : E}
    (hP : P ∈ indexedFace V S) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, i ∉ S → w i = 0) ∧ (∑ i, w i • V i) = P := by
  let K : Set E := {X | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, i ∉ S → w i = 0) ∧ (∑ i, w i • V i) = X}
  have hvertices : V '' (S : Set ι) ⊆ K := by
    rintro X ⟨j, hj, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_, by simp, ?_, by simp⟩
    · intro i
      split_ifs <;> norm_num
    · intro i hi
      have hij : i ≠ j := by rintro rfl; exact hi hj
      simp [hij]
  have hconvex : Convex ℝ K := by
    rw [convex_iff_add_mem]
    rintro X ⟨w, hw, hws, hwz, hwX⟩ Y ⟨v, hv, hvs, hvz, hvY⟩ a b ha hb hab
    refine ⟨fun i => a * w i + b * v i, ?_, ?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hv i))
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hws, hvs, mul_one, hab]
    · intro i hi
      simp [hwz i hi, hvz i hi]
    · simp_rw [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hwX, hvY]
  exact convexHull_min hvertices hconvex hP

lemma encloses_iff_weights (V : ι → E) (P : E) : Encloses V P ↔
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • V i) = P := by
  constructor
  · intro hP
    have h : P ∈ indexedFace V Finset.univ := by simpa [indexedFace, Encloses] using hP
    obtain ⟨w, hw, hs, _, hv⟩ := indexedFace_barycentric V Finset.univ h
    exact ⟨w, hw, hs, hv⟩
  · rintro ⟨w, hw, hs, hv⟩
    have h := mem_indexedFace_of_barycentric V Finset.univ w hw hs (by simp)
    simpa [indexedFace, Encloses, hv] using h

lemma radiusSum_nonneg (V : ι → E) (P : E) : 0 ≤ radiusSum V P :=
  Finset.sum_nonneg (fun _ _ => dist_nonneg)

lemma faceDistanceSum_nonneg (V : ι → E) (P : E) (m : ℕ) :
    0 ≤ faceDistanceSum V P m := Finset.sum_nonneg (fun _ _ => Metric.infDist_nonneg)

def translate (V : ι → E) (P : E) : ι → E := fun i => V i - P

lemma indexedFace_translate (V : ι → E) (P : E) (S : Finset ι) :
    indexedFace (translate V P) S = (fun X => X - P) '' indexedFace V S := by
  let f : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E P
  change convexHull ℝ ((f ∘ V) '' (S : Set ι)) = f '' convexHull ℝ (V '' (S : Set ι))
  rw [f.image_convexHull]
  simp only [Set.image_image]

lemma faceDistance_translate (V : ι → E) (P : E) (S : Finset ι) :
    faceDistance (translate V P) 0 S = faceDistance V P S := by
  rw [faceDistance, indexedFace_translate]
  have hi : Isometry (fun X : E => X - P) := by
    apply Isometry.of_dist_eq
    intro X Y
    simp only [dist_eq_norm]
    congr 1
    abel
  have h := Metric.infDist_image (x := P) (t := indexedFace V S) hi
  simpa only [sub_self, faceDistance] using h

lemma radiusSum_translate (V : ι → E) (P : E) :
    radiusSum (translate V P) 0 = radiusSum V P := by
  simp only [radiusSum, translate, dist_zero_left, dist_eq_norm, norm_sub_rev]

lemma faceDistanceSum_translate (V : ι → E) (P : E) (m : ℕ) :
    faceDistanceSum (translate V P) 0 m = faceDistanceSum V P m := by
  simp only [faceDistanceSum, faceDistance_translate]

lemma encloses_translate (V : ι → E) (P : E) (hP : Encloses V P) :
    Encloses (translate V P) 0 := by
  obtain ⟨w, hw, hs, hv⟩ := (encloses_iff_weights V P).mp hP
  apply (encloses_iff_weights _ _).mpr
  refine ⟨w, hw, hs, ?_⟩
  simp only [translate, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    hv, hs, one_smul, sub_self]

lemma e3_radiusSum (V : Config) (P : E3) : radiusSum V P = vertexSum V P := rfl

lemma e3_closedFacet (V : Config) (i : Fin 4) : closedFacet V i = closedFace V i := by
  simp only [closedFacet, indexedFace, closedFace, faceVertices]
  congr 2
  ext j
  simp

lemma e3_facetDistanceSum (V : Config) (P : E3) :
    facetDistanceSum V P = closedFaceSum V P := by
  simp only [facetDistanceSum, faceDistance, ← closedFacet, e3_closedFacet, closedFaceSum]

end ShieldsKazarinoff.FiniteGeometry
