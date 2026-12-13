module

public import Mathlib

/-!
# Euclidean models of vertices and facets

The carrier and triangular faces are convex hulls. A supporting plane is the
affine span of the vertices opposite a fixed vertex.
-/

@[expose] public section

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Config := Fin 4 → E3

def kappa : ℝ := 2 * Real.sqrt 2

def faceVertices (V : Config) (i : Fin 4) : Set E3 :=
  V '' {j | j ≠ i}

def closedFace (V : Config) (i : Fin 4) : Set E3 :=
  convexHull ℝ (faceVertices V i)

def supportingPlane (V : Config) (i : Fin 4) : AffineSubspace ℝ E3 :=
  affineSpan ℝ (faceVertices V i)

def carrier (V : Config) : Set E3 := convexHull ℝ (Set.range V)

def Nondegenerate (V : Config) : Prop := AffineIndependent ℝ V

def vertexSum (V : Config) (P : E3) : ℝ := ∑ i, dist P (V i)

def closedFaceSum (V : Config) (P : E3) : ℝ :=
  ∑ i, Metric.infDist P (closedFace V i)

def planeFaceSum (V : Config) (P : E3) : ℝ :=
  ∑ i, Metric.infDist P (supportingPlane V i : Set E3)

def PlaneBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    c * planeFaceSum V P ≤ vertexSum V P

def ClosedBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    c * closedFaceSum V P ≤ vertexSum V P

def StrictPlaneBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    c * planeFaceSum V P < vertexSum V P

def StrictClosedBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    c * closedFaceSum V P < vertexSum V P

lemma sqrt_two_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

lemma sqrt_two_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

lemma kappa_pos : 0 < kappa := by
  unfold kappa
  positivity

lemma kappa_sq : kappa ^ 2 = 8 := by
  dsimp [kappa]
  nlinarith [sqrt_two_sq]

lemma vertexSum_nonneg (V : Config) (P : E3) : 0 ≤ vertexSum V P := by
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

lemma closedFaceSum_nonneg (V : Config) (P : E3) :
    0 ≤ closedFaceSum V P := by
  exact Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg

lemma planeFaceSum_nonneg (V : Config) (P : E3) :
    0 ≤ planeFaceSum V P := by
  exact Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg

lemma vertex_mem_carrier (V : Config) (i : Fin 4) : V i ∈ carrier V := by
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

lemma vertex_mem_closedFace (V : Config) {i j : Fin 4} (hji : j ≠ i) :
    V j ∈ closedFace V i := by
  exact subset_convexHull ℝ _ ⟨j, hji, rfl⟩

lemma faceVertices_nonempty (V : Config) (i : Fin 4) :
    (faceVertices V i).Nonempty := by
  obtain ⟨j, hji⟩ := exists_ne i
  exact ⟨V j, j, hji, rfl⟩

lemma closedFace_nonempty (V : Config) (i : Fin 4) :
    (closedFace V i).Nonempty := by
  rcases faceVertices_nonempty V i with ⟨x, hx⟩
  exact ⟨x, subset_convexHull ℝ _ hx⟩

/-- Finite convex combinations, with zero coefficients outside the index set.
This formulation also covers collapsed configurations and repeated vertices. -/
lemma indexedHull_barycentric {ι : Type*} [Fintype ι]
    (V : ι → E3) (I : Set ι) {P : E3}
    (hP : P ∈ convexHull ℝ (V '' I)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, i ∉ I → w i = 0) ∧ (∑ i, w i • V i) = P := by
  classical
  let S : Set E3 := {X | ∃ w : ι → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, i ∉ I → w i = 0) ∧ (∑ i, w i • V i) = X}
  have hvertices : V '' I ⊆ S := by
    rintro X ⟨j, hj, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [h]
    · simp
    · intro i hi
      have hij : i ≠ j := by rintro rfl; exact hi hj
      simp [hij]
    · simp
  have hconvex : Convex ℝ S := by
    rw [convex_iff_add_mem]
    rintro X ⟨w, hw, hw_sum, hw_zero, hw_X⟩
      Y ⟨v, hv, hv_sum, hv_zero, hv_Y⟩ a b ha hb hab
    refine ⟨fun i => a * w i + b * v i, ?_, ?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hv i))
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hv_sum,
        mul_one, hab]
    · intro i hi
      simp [hw_zero i hi, hv_zero i hi]
    · simp_rw [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        hw_X, hv_Y]
  exact convexHull_min hvertices hconvex hP

lemma carrier_barycentric {V : Config} {P : E3} (hP : P ∈ carrier V) :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • V i) = P := by
  have hP' : P ∈ convexHull ℝ (V '' Set.univ) := by
    simpa [carrier] using hP
  obtain ⟨w, hw, hs, _, hsum⟩ := indexedHull_barycentric V Set.univ hP'
  exact ⟨w, hw, hs, hsum⟩

lemma mem_carrier_of_barycentric (V : Config) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) :
    (∑ i, w i • V i) ∈ carrier V := by
  exact (convex_convexHull ℝ (Set.range V)).sum_mem
    (fun i _ => hw i) hs (fun i _ => vertex_mem_carrier V i)

lemma closedFace_barycentric {V : Config} {P : E3} {i : Fin 4}
    (hP : P ∈ closedFace V i) :
    ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      w i = 0 ∧ (∑ j, w j • V j) = P := by
  obtain ⟨w, hw, hs, hz, hsum⟩ :=
    indexedHull_barycentric V {j | j ≠ i} hP
  exact ⟨w, hw, hs, hz i (by simp), hsum⟩

lemma mem_closedFace_of_barycentric (V : Config) (i : Fin 4)
    (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : (∑ j, w j) = 1) (hi : w i = 0) :
    (∑ j, w j • V j) ∈ closedFace V i := by
  classical
  let S := Finset.univ.erase i
  have hs' : ∑ j ∈ S, w j = 1 := by
    simpa [S, hi] using (Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)).trans hs
  have hcomb : (∑ j ∈ S, w j • V j) = ∑ j, w j • V j := by
    simpa [S, hi] using
      (Finset.sum_erase_add Finset.univ (fun j => w j • V j) (Finset.mem_univ i))
  rw [← hcomb]
  exact (convex_convexHull ℝ (faceVertices V i)).sum_mem
    (fun j _ => hw j) hs'
    (fun j hj => vertex_mem_closedFace V (Finset.ne_of_mem_erase hj))

lemma nondegenerate_iff (V : Config) :
    Nondegenerate V ↔ ∀ w : Fin 4 → ℝ,
      (∑ i, w i) = 0 → (∑ i, w i • V i) = 0 → ∀ i, w i = 0 := by
  rw [Nondegenerate, affineIndependent_iff_of_fintype]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  rw [Finset.weightedVSub_eq_linear_combination _ hw]

lemma closedFace_subset_carrier (V : Config) (i : Fin 4) :
    closedFace V i ⊆ carrier V := by
  apply convexHull_mono
  rintro X ⟨j, _, rfl⟩
  exact Set.mem_range_self j

lemma closedFace_subset_supportingPlane (V : Config) (i : Fin 4) :
    closedFace V i ⊆ (supportingPlane V i : Set E3) :=
  convexHull_subset_affineSpan _

lemma isCompact_carrier (V : Config) : IsCompact (carrier V) :=
  (Set.finite_range V).isCompact_convexHull ℝ

lemma isCompact_closedFace (V : Config) (i : Fin 4) :
    IsCompact (closedFace V i) :=
  ((Set.toFinite {j : Fin 4 | j ≠ i}).image V).isCompact_convexHull ℝ

lemma planeFaceSum_le_closedFaceSum (V : Config) (P : E3) :
    planeFaceSum V P ≤ closedFaceSum V P := by
  apply Finset.sum_le_sum
  intro i _
  exact Metric.infDist_le_infDist_of_subset
    (closedFace_subset_supportingPlane V i) (closedFace_nonempty V i)

def InteriorAtZero (V : Config) : Prop :=
  ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, w i • V i) = 0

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

end ShieldsKazarinoff
