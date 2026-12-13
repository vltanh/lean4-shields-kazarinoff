module

public import ShieldsKazarinoff.ShieldsFacetIndexing

/-!
# Centroid and barycentric bounds for closed facets

The witnesses are convex combinations of the opposite vertices.
The bounds apply to arbitrary finite indexed families.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Centroid
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The displacement vectors from the reference point sum to zero. -/
def IsCentroid (V : ι → E) (P : E) : Prop := (∑ i, (V i - P)) = 0

lemma centroid_facet_point (V : ι → E) (hV : (∑ i, V i) = 0)
    (hN : 2 ≤ Fintype.card ι) (i : ι) :
    -(((Fintype.card ι : ℝ) - 1)⁻¹ • V i) ∈ indexedFace V (Finset.univ.erase i) := by
  let n : ℝ := (Fintype.card ι : ℝ) - 1
  have hn : 0 < n := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    dsimp [n]
    linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = n := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    rw [Nat.cast_sub (by omega)]
    simp [n]
  have hsum : (∑ j ∈ Finset.univ.erase i, V j) = -V i := by
    have h := Finset.sum_erase_add Finset.univ V (Finset.mem_univ i)
    rw [hV] at h
    exact eq_neg_of_add_eq_zero_left h
  have hmem := mem_indexedFace_of_weights V (Finset.univ.erase i)
    (fun _ => n⁻¹) (fun _ _ => (inv_pos.mpr hn).le)
    (by simp only [Finset.sum_const, nsmul_eq_mul, hcard]; exact mul_inv_cancel₀ (ne_of_gt hn))
  simpa only [← Finset.smul_sum, hsum, smul_neg] using hmem

theorem centroid_facet_bound (V : ι → E) (P : E)
    (hP : IsCentroid V P) (hN : 2 ≤ Fintype.card ι) (i : ι) :
    faceDistance V P (Finset.univ.erase i) ≤
      dist P (V i) / ((Fintype.card ι : ℝ) - 1) := by
  have hn : 0 < (Fintype.card ι : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    linarith
  have hm := centroid_facet_point (translate V P) hP hN i
  have hd := Metric.infDist_le_dist_of_mem (x := (0 : E)) hm
  change faceDistance (translate V P) 0 (Finset.univ.erase i) ≤ _ at hd
  rw [faceDistance_translate, dist_zero_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hn).le] at hd
  simpa only [FiniteGeometry.translate, dist_eq_norm, norm_sub_rev, div_eq_mul_inv, mul_comm] using hd

theorem centroid_facetDistanceSum_le (V : ι → E) (P : E)
    (hP : IsCentroid V P) (hN : 2 ≤ Fintype.card ι) :
    facetDistanceSum V P ≤ radiusSum V P / ((Fintype.card ι : ℝ) - 1) := by
  have h := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => centroid_facet_bound V P hP hN i)
  simpa only [facetDistanceSum, ← Finset.sum_div, radiusSum] using h

theorem centroid_closedFaceSum_le (V : ι → E) (P : E)
    (hP : IsCentroid V P) (hN : 2 ≤ Fintype.card ι) :
    faceDistanceSum V P (Fintype.card ι - 1) ≤
      radiusSum V P / ((Fintype.card ι : ℝ) - 1) := by
  rw [faceDistanceSum_codim_one V P (by omega)]
  exact centroid_facetDistanceSum_le V P hP hN

/-- The opposite-facet barycentric witness. -/
lemma barycentric_facet_point (V : ι → E) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1)
    (hV : (∑ j, w j • V j) = 0) (i : ι) (hi : w i < 1) :
    (-(w i / (1 - w i))) • V i ∈ indexedFace V (Finset.univ.erase i) := by
  have hd : 0 < 1 - w i := sub_pos.mpr hi
  have hsum : (∑ j ∈ Finset.univ.erase i, w j) = 1 - w i := by
    have h := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
    rw [hs] at h
    linarith
  have hvec : (∑ j ∈ Finset.univ.erase i, w j • V j) = -(w i • V i) := by
    have h := Finset.sum_erase_add Finset.univ (fun j => w j • V j) (Finset.mem_univ i)
    rw [hV] at h
    exact eq_neg_of_add_eq_zero_left h
  have hm := mem_indexedFace_of_weights V (Finset.univ.erase i)
    (fun j => w j / (1 - w i)) (fun j _ => div_nonneg (hw j) hd.le)
    (by rw [← Finset.sum_div, hsum]; exact div_self (ne_of_gt hd))
  have heq : (∑ j ∈ Finset.univ.erase i, (w j / (1 - w i)) • V j) =
      (-(w i / (1 - w i))) • V i := by
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum, hvec, smul_neg, smul_smul, neg_smul]
  rw [heq] at hm
  exact hm

/-- The opposite closed-facet distance in terms of the barycentric weight
and distance of the omitted vertex. -/
theorem barycentric_facet_bound (V : ι → E) (P : E) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1)
    (hP : (∑ j, w j • V j) = P) (i : ι) (hi : w i < 1) :
    faceDistance V P (Finset.univ.erase i) ≤
      dist P (V i) * w i / (1 - w i) := by
  have hzero : (∑ j, w j • translate V P j) = 0 := by
    simp only [FiniteGeometry.translate, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hP, hs, one_smul, sub_self]
  have hm := barycentric_facet_point (translate V P) w hw hs hzero i hi
  have hd := Metric.infDist_le_dist_of_mem (x := (0 : E)) hm
  change faceDistance (translate V P) 0 (Finset.univ.erase i) ≤ _ at hd
  rw [faceDistance_translate, dist_zero_left, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (hw i) (sub_pos.mpr hi).le)] at hd
  have hnorm : ‖FiniteGeometry.translate V P i‖ = dist P (V i) := by
    rw [FiniteGeometry.translate, dist_eq_norm, norm_sub_rev]
  rw [hnorm] at hd
  calc
    _ ≤ (w i / (1 - w i)) * dist P (V i) := hd
    _ = _ := by ring

/-- If all barycentric coordinates are at most `1 / (1 + K)`, the closed
facet sum is at most the vertex sum divided by `K`. -/
theorem barycentric_facetDistanceSum_le (V : ι → E) (P : E) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1)
    (hP : (∑ j, w j • V j) = P) (K : ℝ) (hK : 0 < K)
    (hsmall : ∀ i, w i ≤ 1 / (1 + K)) :
    K * facetDistanceSum V P ≤ radiusSum V P := by
  have hden : 0 < 1 + K := by linarith
  have hratio (i : ι) : w i < 1 ∧ K * (w i / (1 - w i)) ≤ 1 := by
    have hlin := (le_div_iff₀ hden).mp (hsmall i)
    have hi : w i < 1 := by
      have hp := mul_nonneg hK.le (hw i)
      by_contra h
      have hg : 1 ≤ w i := le_of_not_gt h
      have hk := mul_le_mul_of_nonneg_left hg hK.le
      nlinarith
    refine ⟨hi, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hi)]
    nlinarith
  have hpoint (i : ι) : K * faceDistance V P (Finset.univ.erase i) ≤ dist P (V i) := by
    have h := mul_le_mul_of_nonneg_left
      (barycentric_facet_bound V P w hw hs hP i (hratio i).1) hK.le
    have ht := mul_le_mul_of_nonneg_left (hratio i).2 (dist_nonneg : 0 ≤ dist P (V i))
    calc
      _ ≤ K * (dist P (V i) * w i / (1 - w i)) := h
      _ = dist P (V i) * (K * (w i / (1 - w i))) := by ring
      _ ≤ dist P (V i) * 1 := ht
      _ = _ := mul_one _
  simpa only [facetDistanceSum, radiusSum, Finset.mul_sum] using
    Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hpoint i)

end ShieldsKazarinoff.Centroid
