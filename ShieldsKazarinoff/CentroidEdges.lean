module

public import ShieldsKazarinoff.CentroidFacets
public import ShieldsKazarinoff.SegmentBounds

/-!
# Centroid edge inequality with a radius-variance remainder

The angle-bisector point bounds the distance to each closed segment.
Summing the squared bounds at the centroid gives a correction proportional
to the sum of squared deviations of the vertex radii from their mean.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Centroid
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma segmentDistance0_sq_le (A B : E) :
    segmentDistance0 A B ^ 2 ≤ (‖A‖ * ‖B‖ + ⟪A, B⟫) / 2 := by
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  have h := segmentDistance0_le_angular A B hA hB
  have hc := Angular.cosine_sq (direction A) (direction B)
    (direction_norm A hA) (direction_norm B hB)
  have hip : ⟪A, B⟫ = ‖A‖ * ‖B‖ * ⟪direction A, direction B⟫ := by
    calc
      _ = ⟪‖A‖ • direction A, ‖B‖ • direction B⟫ :=
        congrArg₂ (fun X Y : E => ⟪X, Y⟫)
          (radius_direction A).symm (radius_direction B).symm
      _ = _ := by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hsquare : (Real.sqrt ‖A‖ * Real.sqrt ‖B‖ *
      Angular.cosine (direction A) (direction B)) ^ 2 =
      (‖A‖ * ‖B‖ + ⟪A, B⟫) / 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg A), Real.sq_sqrt (norm_nonneg B)]
    have hh := congrArg (fun t : ℝ => ‖A‖ * ‖B‖ * t) hc
    nlinarith only [hh, hip]
  rw [← hsquare]
  exact (sq_le_sq₀ (segmentDistance0_nonneg A B)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Angular.cosine_nonneg _ _))).mpr h

def radiusSquareSum (V : ι → E) (P : E) : ℝ := ∑ i, dist P (V i) ^ 2

def radiusVariance (V : ι → E) (P : E) : ℝ :=
  ∑ i, (dist P (V i) - radiusSum V P / (Fintype.card ι : ℝ)) ^ 2

omit [DecidableEq ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma radiusVariance_nonneg (V : ι → E) (P : E) : 0 ≤ radiusVariance V P :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] in
lemma centroid_pair_quadratic (V : ι → E) (hV : (∑ i, V i) = 0) :
    pairSum (fun i j => (‖V i‖ * ‖V j‖ + ⟪V i, V j⟫) / 2) =
      ((∑ i, ‖V i‖) ^ 2 - 2 * ∑ i, ‖V i‖ ^ 2) / 4 := by
  have hproduct : (∑ i, ∑ j, ‖V i‖ * ‖V j‖) = (∑ i, ‖V i‖) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  have hinner : (∑ i, ∑ j, ⟪V i, V j⟫) = 0 := by
    simp_rw [← inner_sum]
    rw [← sum_inner, hV, inner_zero_left]
  have hfull : (∑ i, ∑ j, (‖V i‖ * ‖V j‖ + ⟪V i, V j⟫) / 2) =
      (∑ i, ‖V i‖) ^ 2 / 2 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hproduct, hinner, add_zero]
  have hdiag : (∑ i, (‖V i‖ * ‖V i‖ + ⟪V i, V i⟫) / 2) =
      ∑ i, ‖V i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [pairSum, sum_offDiagonal, hfull, hdiag]
  ring

lemma centroid_squared_edge_sum_zero (V : ι → E) (hV : (∑ i, V i) = 0) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard 2, faceDistance V 0 S ^ 2) ≤
      ((∑ i, ‖V i‖) ^ 2 - 2 * ∑ i, ‖V i‖ ^ 2) / 4 := by
  have hp : pairSum (fun i j => segmentDistance0 (V i) (V j) ^ 2) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard 2, faceDistance V 0 S ^ 2 := by
    calc
      _ = pairSum (fun i j => faceDistance V 0 {i, j} ^ 2) := by
        congr 1
        funext i j
        rw [faceDistance_pair]
        rfl
      _ = _ := pairSum_eq_subset_sum (fun S => faceDistance V 0 S ^ 2)
  rw [← hp]
  calc
    _ ≤ pairSum (fun i j => (‖V i‖ * ‖V j‖ + ⟪V i, V j⟫) / 2) :=
      pairSum_mono (fun i j _ => segmentDistance0_sq_le (V i) (V j))
    _ = _ := centroid_pair_quadratic V hV

/-- The centroid edge inequality in terms of the radial second moment. -/
theorem centroid_edges_second_moment (V : ι → E) (P : E) (hP : IsCentroid V P) :
    faceDistanceSum V P 2 ^ 2 ≤
      (Nat.choose (Fintype.card ι) 2 : ℝ) *
        (radiusSum V P ^ 2 - 2 * radiusSquareSum V P) / 4 := by
  have hsq := centroid_squared_edge_sum_zero (FiniteGeometry.translate V P) hP
  have hnorm (i : ι) : ‖FiniteGeometry.translate V P i‖ = dist P (V i) := by
    rw [FiniteGeometry.translate, dist_eq_norm, norm_sub_rev]
  have hR : (∑ i, ‖FiniteGeometry.translate V P i‖) = radiusSum V P := by
    simp only [hnorm, radiusSum]
  have hQ : (∑ i, ‖FiniteGeometry.translate V P i‖ ^ 2) = radiusSquareSum V P := by
    simp only [hnorm, radiusSquareSum]
  simp only [faceDistance_translate, hR, hQ] at hsq
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset ι).powersetCard 2) (fun _ => (1 : ℝ))
    (faceDistance V P)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_powersetCard, Finset.card_univ] at hCS
  have hmul := mul_le_mul_of_nonneg_left hsq
    (Nat.cast_nonneg (Nat.choose (Fintype.card ι) 2) :
      (0 : ℝ) ≤ Nat.choose (Fintype.card ι) 2)
  change faceDistanceSum V P 2 ^ 2 ≤ _ at hCS
  calc
    _ ≤ (Nat.choose (Fintype.card ι) 2 : ℝ) *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard 2, faceDistance V P S ^ 2 := hCS
    _ ≤ (Nat.choose (Fintype.card ι) 2 : ℝ) *
        ((radiusSum V P ^ 2 - 2 * radiusSquareSum V P) / 4) := hmul
    _ = _ := by ring

omit [DecidableEq ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma radiusVariance_eq (V : ι → E) (P : E) (hN : 0 < Fintype.card ι) :
    radiusVariance V P = radiusSquareSum V P - radiusSum V P ^ 2 / (Fintype.card ι : ℝ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold radiusVariance radiusSquareSum
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  change (∑ i, dist P (V i) ^ 2) -
    2 * radiusSum V P * (radiusSum V P / (Fintype.card ι : ℝ)) +
    (Fintype.card ι : ℝ) * (radiusSum V P / (Fintype.card ι : ℝ)) ^ 2 = _
  field_simp [hn]
  ring

/-- **Centroid edge variance refinement.** The squared deviations of the
vertex radii from their mean strengthen the bound. -/
theorem centroid_edges_variance (V : ι → E) (P : E)
    (hP : IsCentroid V P) (hN : 0 < Fintype.card ι) :
    faceDistanceSum V P 2 ^ 2 ≤
      (((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) / 8) * radiusSum V P ^ 2 -
      (Nat.choose (Fintype.card ι) 2 : ℝ) / 2 * radiusVariance V P := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have heq : (Nat.choose (Fintype.card ι) 2 : ℝ) *
      (radiusSum V P ^ 2 - 2 * radiusSquareSum V P) / 4 =
      (((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) / 8) * radiusSum V P ^ 2 -
      (Nat.choose (Fintype.card ι) 2 : ℝ) / 2 * radiusVariance V P := by
    rw [radiusVariance_eq V P hN, Nat.cast_choose_two]
    field_simp [hn]
    ring
  rw [← heq]
  exact centroid_edges_second_moment V P hP

theorem centroid_edges_bound (V : ι → E) (P : E)
    (hP : IsCentroid V P) (hN : 2 ≤ Fintype.card ι) :
    faceDistanceSum V P 2 ≤
      Real.sqrt (((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) / 8) * radiusSum V P := by
  let a : ℝ := ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) / 8
  have ha : 0 ≤ a := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have h := centroid_edges_variance V P hP (by omega)
  have hv : 0 ≤ (Nat.choose (Fintype.card ι) 2 : ℝ) / 2 * radiusVariance V P :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (radiusVariance_nonneg V P)
  have hsq : faceDistanceSum V P 2 ^ 2 ≤ (Real.sqrt a * radiusSum V P) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha]
    exact h.trans (sub_le_self _ hv)
  exact (sq_le_sq₀ (faceDistanceSum_nonneg V P 2)
    (mul_nonneg (Real.sqrt_nonneg _) (radiusSum_nonneg V P))).mp hsq

theorem centroid_four_edges_variance (V : Fin 4 → E) (P : E) (hP : IsCentroid V P) :
    faceDistanceSum V P 2 ^ 2 ≤
      (3 / 4 : ℝ) * radiusSum V P ^ 2 - 3 * radiusVariance V P := by
  have h := centroid_edges_variance V P hP (by decide)
  norm_num [Nat.choose] at h ⊢
  exact h

end ShieldsKazarinoff.Centroid
