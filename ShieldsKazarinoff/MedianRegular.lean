module

public import ShieldsKazarinoff.MedianHierarchy

/-!
# Regular-simplex attainment of the median hierarchy

The regular Gram matrix characterizes the centered vertices and locates
their geometric median and the closest point on each closed face. The
corresponding face distances attain every level of the hierarchy.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The regular-simplex Gram matrix with circumradius `r`, centered at `P`. -/
def RegularGram (V : ι → E) (P : E) (r : ℝ) : Prop :=
  ∀ i j, ⟪V i - P, V j - P⟫ =
    if i = j then r ^ 2 else -(r ^ 2) / ((Fintype.card ι : ℝ) - 1)

omit [FiniteDimensional ℝ E] in
lemma regular_norm (V : ι → E) (P : E) (r : ℝ)
    (hr : 0 ≤ r) (hV : RegularGram V P r) (i : ι) : ‖V i - P‖ = r := by
  have h := hV i i
  simp only [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp h

omit [FiniteDimensional ℝ E] in
lemma regular_translate (V : ι → E) (P : E) (r : ℝ) (hV : RegularGram V P r) :
    RegularGram (FiniteGeometry.translate V P) 0 r := by
  simpa only [RegularGram, FiniteGeometry.translate, sub_zero] using hV

omit [Fintype ι] in
lemma sum_ite_one (S : Finset ι) (i : ι) (hi : i ∈ S) (a b : ℝ) :
    (∑ j ∈ S, if j = i then a else b) = (S.card : ℝ) * b + (a - b) := by
  calc
    _ = ∑ j ∈ S, (b + if j = i then a - b else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, hi, nsmul_eq_mul]

omit [FiniteDimensional ℝ E] in
lemma regular_column_sum (V : ι → E) (P : E) (r : ℝ)
    (hV : RegularGram V P r) (hN : 2 ≤ Fintype.card ι)
    (S : Finset ι) (i : ι) (hi : i ∈ S) :
    (∑ j ∈ S, ⟪V j - P, V i - P⟫) =
      r ^ 2 * ((Fintype.card ι : ℝ) - S.card) / ((Fintype.card ι : ℝ) - 1) := by
  have hn : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    linarith
  rw [Finset.sum_congr rfl (fun j _ => hV j i), sum_ite_one S i hi]
  field_simp [hn]
  ring

omit [FiniteDimensional ℝ E] in
lemma regular_sum_zero (V : ι → E) (P : E) (r : ℝ)
    (hV : RegularGram V P r) (hN : 2 ≤ Fintype.card ι) :
    (∑ i, (V i - P)) = 0 := by
  have hcol (i : ι) : ⟪∑ j, (V j - P), V i - P⟫ = 0 := by
    rw [sum_inner]
    simpa only [Finset.card_univ, sub_self, mul_zero, zero_div] using
      regular_column_sum V P r hV hN Finset.univ i (Finset.mem_univ i)
  have hnorm : ‖∑ i, (V i - P)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp only [hcol, Finset.sum_const_zero]
  apply norm_eq_zero.mp
  nlinarith only [hnorm, norm_nonneg (∑ i, (V i - P))]

theorem regular_isGeometricMedian (V : ι → E) (P : E) (r : ℝ)
    (hr : 0 < r) (hV : RegularGram V P r) (hN : 2 ≤ Fintype.card ι) :
    IsGeometricMedian V P := by
  let d : BalancedDirections V P := {
    direction := fun i => r⁻¹ • (V i - P)
    norm_le := by
      intro i
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
        regular_norm V P r hr.le hV i, inv_mul_cancel₀ (ne_of_gt hr)]
    balance := by
      rw [← Finset.smul_sum, regular_sum_zero V P r hV hN, smul_zero]
    radial := by
      intro i
      rw [regular_norm V P r hr.le hV i, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hr), one_smul] }
  exact d.isGeometricMedian

lemma regular_faceDistance_zero (V : ι → E) (r : ℝ)
    (hr : 0 ≤ r) (hV : RegularGram V 0 r) (hN : 2 ≤ Fintype.card ι)
    (S : Finset ι) (hS : S.Nonempty) :
    faceDistance V 0 S = r *
      Real.sqrt (((Fintype.card ι : ℝ) - S.card) /
        ((S.card : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by
  let m : ℝ := S.card
  let a : ℝ := ((Fintype.card ι : ℝ) - S.card) /
    ((S.card : ℝ) * ((Fintype.card ι : ℝ) - 1))
  let q : ℝ := r ^ 2 * a
  let X : E := m⁻¹ • ∑ i ∈ S, V i
  have hm : 0 < m := by
    change 0 < (S.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hn : 0 < (Fintype.card ι : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    linarith
  have ha : 0 ≤ a := by
    have hle : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ S
    exact div_nonneg (sub_nonneg.mpr hle) (mul_nonneg hm.le hn.le)
  have hXmem : X ∈ indexedFace V S := by
    have h := mem_indexedFace_of_weights V S (fun _ => m⁻¹)
      (fun _ _ => (inv_pos.mpr hm).le)
      (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (ne_of_gt hm))
    simpa only [← Finset.smul_sum] using h
  have hvertex (i : ι) (hi : i ∈ S) : ⟪X, V i⟫ = q := by
    have hcol := regular_column_sum V 0 r hV hN S i hi
    simp only [sub_zero] at hcol
    dsimp [X]
    rw [real_inner_smul_left, sum_inner, hcol]
    dsimp [q, a, m]
    field_simp [show (S.card : ℝ) ≠ 0 from ne_of_gt hm, ne_of_gt hn]
  have hnorm : ‖X‖ ^ 2 = q := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪X, m⁻¹ • ∑ i ∈ S, V i⟫ = q
    rw [real_inner_smul_right, inner_sum, Finset.sum_congr rfl hvertex]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change m⁻¹ * (m * q) = q
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm), one_mul]
  have hconstant {Y : E} (hY : Y ∈ indexedFace V S) : ⟪X, Y⟫ = q := by
    obtain ⟨w, hw, hs, hz, hwY⟩ := indexedFace_barycentric V S hY
    rw [← hwY, inner_sum]
    simp_rw [real_inner_smul_right]
    calc
      _ = ∑ i, w i * q := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · rw [hvertex i hi]
        · simp only [hz i hi, zero_mul]
      _ = q := by rw [← Finset.sum_mul, hs, one_mul]
  have hlower : ‖X‖ ≤ faceDistance V 0 S := by
    apply (Metric.le_infDist (indexedFace_nonempty V hS)).mpr
    intro Y hY
    rw [dist_zero_left]
    have hCS := real_inner_le_norm X Y
    rw [hconstant hY, ← hnorm, pow_two] at hCS
    by_cases hX : ‖X‖ = 0
    · simpa only [hX] using norm_nonneg Y
    · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX))).mp hCS
  have hdist : faceDistance V 0 S = ‖X‖ :=
    le_antisymm (by simpa only [faceDistance, dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : E)) hXmem) hlower
  rw [hdist]
  apply (sq_eq_sq₀ (norm_nonneg X) (mul_nonneg hr (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt ha, hnorm]

/-- The closest point on every regular closed face is its centroid. -/
theorem regular_faceDistance (V : ι → E) (P : E) (r : ℝ)
    (hr : 0 ≤ r) (hV : RegularGram V P r) (hN : 2 ≤ Fintype.card ι)
    (S : Finset ι) (hS : S.Nonempty) :
    faceDistance V P S = r *
      Real.sqrt (((Fintype.card ι : ℝ) - S.card) /
        ((S.card : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by
  rw [← faceDistance_translate V P S]
  exact regular_faceDistance_zero (FiniteGeometry.translate V P) r hr
    (regular_translate V P r hV) hN S hS

/-- A regular Gram configuration attains the coefficient at every face size. -/
theorem regular_hierarchy_equality (V : ι → E) (P : E) (r : ℝ)
    (hr : 0 ≤ r) (hV : RegularGram V P r) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (_hmN : m < Fintype.card ι) :
    faceDistanceSum V P m = hierarchyCoefficient (Fintype.card ι) m * radiusSum V P := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  have hR : radiusSum V P = (Fintype.card ι : ℝ) * r := by
    unfold radiusSum
    have hri (i : ι) : dist P (V i) = r := by
      rw [dist_eq_norm, norm_sub_rev]
      exact regular_norm V P r hr hV i
    simp only [hri, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpoint (S : Finset ι) (hS : S ∈ (Finset.univ : Finset ι).powersetCard m) :
      faceDistance V P S = r * Real.sqrt (((Fintype.card ι : ℝ) - m) /
        ((m : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by
    have hcard := (Finset.mem_powersetCard.mp hS).2
    rw [regular_faceDistance V P r hr hV (by omega) S
      (Finset.card_pos.mp (by omega)), hcard]
  unfold faceDistanceSum
  rw [Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  rw [hR]
  unfold hierarchyCoefficient
  field_simp [hn]

end ShieldsKazarinoff.Median
