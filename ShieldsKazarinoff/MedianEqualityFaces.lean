module

public import ShieldsKazarinoff.MedianEqualitySaturation

/-!
# Equal radii and closest centroids from hierarchy equality

Equality in the arithmetic-harmonic mean bound supplies equal radii.
Closest-point orthogonality at the centroid supplies the Gram equations.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma harmonic_face_bound_inverse (V : ι → E) (P : E)
    (d : BalancedDirections V P) (S : Finset ι) (hS : S.Nonempty)
    (hr : ∀ i ∈ S, 0 < ‖V i - P‖) :
    faceDistance V P S ≤ (∑ i ∈ S, ‖V i - P‖⁻¹)⁻¹ *
      ‖∑ i ∈ S, d.direction i‖ := by
  let D : ℝ := ∑ i ∈ S, ‖V i - P‖⁻¹
  have hD : 0 < D := Finset.sum_pos (fun i hi => inv_pos.mpr (hr i hi)) hS
  let w : ι → ℝ := fun i => ‖V i - P‖⁻¹ / D
  have hw : ∀ i ∈ S, 0 ≤ w i := by
    intro i hi
    exact (div_pos (inv_pos.mpr (hr i hi)) hD).le
  have hws : (∑ i ∈ S, w i) = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hD)
  have hXmem := mem_indexedFace_of_weights (FiniteGeometry.translate V P) S w hw hws
  have hunit (i : ι) (hi : i ∈ S) :
      ‖V i - P‖⁻¹ • (V i - P) = d.direction i := by
    calc
      _ = ‖V i - P‖⁻¹ • (‖V i - P‖ • d.direction i) :=
        congrArg (fun X => ‖V i - P‖⁻¹ • X) (d.radial i).symm
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hr i hi)), one_smul]
  have hX : (∑ i ∈ S, w i • FiniteGeometry.translate V P i) =
      D⁻¹ • ∑ i ∈ S, d.direction i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hunit i hi, smul_smul]
    dsimp [w, FiniteGeometry.translate]
    congr 1
    ring
  have h := Metric.infDist_le_dist_of_mem (x := (0 : E)) hXmem
  change faceDistance (FiniteGeometry.translate V P) 0 S ≤ _ at h
  rw [faceDistance_translate, dist_zero_left, hX, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)] at h
  exact h

/-- Equality in any admissible level of the hierarchy forces all distances
from the median to the indexed vertices to agree. -/
lemma radii_equal_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    ∀ i j, ‖V i - P‖ = ‖V j - P‖ := by
  have hr := positive_radii_of_hierarchy_equality d hN m hm hmN hR heq
  have hface := (hierarchy_equality_saturates d hN m hm hmN heq).1
  intro i j
  obtain ⟨S, hSU, hcard, hiS, hjS⟩ := exists_subset_pair_card
    (Finset.univ : Finset ι) i j (Finset.mem_univ i) (Finset.mem_univ j)
    m hm (by simpa using Nat.le_of_lt hmN)
  have hS : S ∈ (Finset.univ : Finset ι).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨hSU, hcard⟩
  have hne : S.Nonempty := ⟨i, hiS⟩
  let R : ℝ := ∑ k ∈ S, ‖V k - P‖
  let D : ℝ := ∑ k ∈ S, ‖V k - P‖⁻¹
  let a : ℝ := ‖∑ k ∈ S, d.direction k‖
  have hD : 0 < D := Finset.sum_pos (fun k _ => inv_pos.mpr (hr k)) hne
  have ha : 0 < a := by
    change 0 < ‖∑ k ∈ S, d.direction k‖
    rw [subset_norm_of_hierarchy_equality d hN m hm hmN heq i (hr i) S hS hiS]
    exact medianSampleNorm_pos (Fintype.card ι) m hN hm hmN
  have hdist : faceDistance V P S ≤ D⁻¹ * a :=
    harmonic_face_bound_inverse V P d S hne (fun k _ => hr k)
  have hface' : faceDistance V P S = (R / (m : ℝ) ^ 2) * a := by
    rw [hface S hS]
    dsimp [R, a]
    ring
  have hinverse : D⁻¹ ≤ R / (m : ℝ) ^ 2 := by
    simpa only [hcard] using
      inverse_sum_le_mean S hne (fun k => ‖V k - P‖) (fun k _ => hr k)
  have hcoeff : D⁻¹ = R / (m : ℝ) ^ 2 := by
    apply le_antisymm hinverse
    rw [hface'] at hdist
    exact (mul_le_mul_iff_left₀ ha).mp hdist
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hRvalue : R = D⁻¹ * (m : ℝ) ^ 2 :=
    (div_eq_iff (pow_ne_zero _ hm0)).mp hcoeff.symm
  have hprod : R * D = (S.card : ℝ) ^ 2 := by
    rw [hcard, hRvalue]
    field_simp [ne_of_gt hD]
  exact radii_eq_of_inverse_mean_equality S (fun k => ‖V k - P‖)
    (fun k _ => hr k) hprod i hiS j hjS

lemma radius_eq_mean_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) (i : ι) :
    ‖V i - P‖ = radiusSum V P / (Fintype.card ι : ℝ) := by
  have hr := radii_equal_of_hierarchy_equality d hN m hm hmN hR heq
  have hsum : radiusSum V P = (Fintype.card ι : ℝ) * ‖V i - P‖ := by
    unfold radiusSum
    simp only [dist_eq_norm]
    rw [Finset.sum_congr rfl (fun j _ => (norm_sub_rev P (V j)).trans (hr j i))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  rw [hsum]
  field_simp [hN0]

omit [FiniteDimensional ℝ E] in
/-- The projection characterization needed here, for an arbitrary real
inner-product space of finite dimension. -/
lemma median_closest_point_inner {K : Set E} (hK : Convex ℝ K)
    {X : E} (hX : X ∈ K) (hmin : Metric.infDist 0 K = ‖X‖)
    {Y : E} (hY : Y ∈ K) : ‖X‖ ^ 2 ≤ ⟪X, Y⟫ := by
  have hnorm : ‖(0 : E) - X‖ = ⨅ w : K, ‖(0 : E) - w‖ := by
    simpa only [Metric.infDist_eq_iInf, dist_zero_left, zero_sub, norm_neg]
      using hmin.symm
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hX).mp hnorm Y hY
  simp only [zero_sub, inner_neg_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- A centroid that is a closest point is perpendicular to every difference
of vertices in its face. The positivity of all barycentric weights matters. -/
lemma closest_centroid_inner_difference (W : ι → E) (S : Finset ι)
    (hS : S.Nonempty)
    (hmin : faceDistance W 0 S = ‖(S.card : ℝ)⁻¹ • ∑ k ∈ S, W k‖) :
    ∀ i ∈ S, ∀ j ∈ S, ⟪∑ k ∈ S, W k, W i - W j⟫ = 0 := by
  let X : E := (S.card : ℝ)⁻¹ • ∑ k ∈ S, W k
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hXmem : X ∈ indexedFace W S := by
    have h := mem_indexedFace_of_weights W S (fun _ => (S.card : ℝ)⁻¹)
      (fun _ _ => (inv_pos.mpr hc).le)
      (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (ne_of_gt hc))
    simpa only [← Finset.smul_sum] using h
  have hXsum : (S.card : ℝ) • X = ∑ k ∈ S, W k := by
    dsimp [X]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  have hle (i : ι) (hi : i ∈ S) : ‖X‖ ^ 2 ≤ ⟪X, W i⟫ :=
    median_closest_point_inner (convex_convexHull ℝ _) hXmem hmin
      (vertex_mem_indexedFace W hi)
  have hsum : (∑ i ∈ S, ⟪X, W i⟫) = (S.card : ℝ) * ‖X‖ ^ 2 := by
    rw [← inner_sum, ← hXsum, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hequal : ∀ i ∈ S, ‖X‖ ^ 2 = ⟪X, W i⟫ := by
    apply term_eq_of_sum_eq hle
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsum.symm
  intro i hi j hj
  rw [← hXsum, real_inner_smul_left, inner_sub_right,
    ← hequal i hi, ← hequal j hj, sub_self, mul_zero]

/-- Equality makes the centroid of every indexed `m`-face its actual closest
point to the median. -/
lemma centroid_minimum_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P)
    (S : Finset ι) (hS : S ∈ (Finset.univ : Finset ι).powersetCard m) :
    faceDistance (FiniteGeometry.translate V P) 0 S =
      ‖(S.card : ℝ)⁻¹ • ∑ k ∈ S, FiniteGeometry.translate V P k‖ := by
  let r : ℝ := radiusSum V P / (Fintype.card ι : ℝ)
  have hNpos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hr : 0 < r := div_pos hR hNpos
  have hrad (i : ι) : ‖V i - P‖ = r :=
    radius_eq_mean_of_hierarchy_equality d hN m hm hmN hR heq i
  have hvec (i : ι) : FiniteGeometry.translate V P i = r • d.direction i := by
    simpa only [FiniteGeometry.translate, hrad] using (d.radial i).symm
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [faceDistance_translate, (hierarchy_equality_saturates d hN m hm hmN heq).1 S hS]
  simp_rw [hrad, hvec]
  rw [← Finset.smul_sum, Finset.sum_const, nsmul_eq_mul, hcard,
    smul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr hmpos) hr)]
  field_simp [ne_of_gt hmpos]

/-- The balanced unit directions inherit the closest-centroid orthogonality
equations after the common positive radius is canceled. -/
lemma subset_inner_difference_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P)
    (S : Finset ι) (hS : S ∈ (Finset.univ : Finset ι).powersetCard m)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
    (∑ k ∈ S, ⟪d.direction i - d.direction j, d.direction k⟫) = 0 := by
  let r : ℝ := radiusSum V P / (Fintype.card ι : ℝ)
  have hr : 0 < r := div_pos hR (by exact_mod_cast (show 0 < Fintype.card ι by omega))
  have hrad (k : ι) : ‖V k - P‖ = r :=
    radius_eq_mean_of_hierarchy_equality d hN m hm hmN hR heq k
  have hvec (k : ι) : FiniteGeometry.translate V P k = r • d.direction k := by
    simpa only [FiniteGeometry.translate, hrad] using (d.radial k).symm
  have hproj := closest_centroid_inner_difference (FiniteGeometry.translate V P) S ⟨i, hi⟩
    (centroid_minimum_of_hierarchy_equality d hN m hm hmN hR heq S hS) i hi j hj
  simp_rw [hvec] at hproj
  rw [← Finset.smul_sum, ← smul_sub, real_inner_smul_left, real_inner_smul_right] at hproj
  have hinner : ⟪∑ k ∈ S, d.direction k, d.direction i - d.direction j⟫ = 0 := by
    have hh := (mul_eq_zero.mp hproj).resolve_left (ne_of_gt hr)
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hr)
  rw [← inner_sum, real_inner_comm]
  exact hinner

end ShieldsKazarinoff.Median
