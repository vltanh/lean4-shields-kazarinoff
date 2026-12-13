import ShieldsKazarinoff.DeficitGram

/-!
# Three unit vectors with a nonnegative balancing relation

Uncompiled draft.  The factorization below replaces a planar cone argument in
the three-support case.  Zero weights are included: the two remaining unit
vectors are antipodal and the norm of the unweighted sum is exactly one.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma balanced_unit_triangle_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {u v w : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hbal : a • u + b • v + c • w = 0) : c ≤ a + b := by
  have heq : a • u + b • v = -(c • w) := eq_neg_of_add_eq_zero_left hbal
  have heqnorm : ‖a • u + b • v‖ = c := by
    rw [heq, norm_neg, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    c = ‖a • u + b • v‖ := heqnorm.symm
    _ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    _ = a + b := by
      simp [norm_smul, hu, hv, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

lemma balanced_two_units_antipodal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a + b) {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hbal : a • u + b • v = 0) : u + v = 0 := by
  have heq : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hbal
  have hab : a = b := by
    have := congrArg (fun X : E3 => ‖X‖) heq
    simpa [norm_smul, hu, hv, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] using this
  have ha' : 0 < a := by linarith
  have hsmul : a • (u + v) = 0 := by
    simpa [smul_add, ← hab] using hbal
  exact (smul_eq_zero.mp hsmul).resolve_left (ne_of_gt ha')

/-- The Heron-factor proof for three strictly positive coefficients. -/
theorem positive_balanced_unit_triple_sum_norm_le_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {u v w : E3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hbal : a • u + b • v + c • w = 0) : ‖u + v + w‖ ≤ 1 := by
  have hbal02 : a • u + c • w + b • v = 0 := by
    calc
      a • u + c • w + b • v = a • u + b • v + c • w := by abel
      _ = 0 := hbal
  have hbal12 : b • v + c • w + a • u = 0 := by
    calc
      b • v + c • w + a • u = a • u + b • v + c • w := by abel
      _ = 0 := hbal
  have habc := balanced_unit_triangle_le ha.le hb.le hc.le hu hv hw hbal
  have hacb := balanced_unit_triangle_le ha.le hc.le hb.le hu hw hv hbal02
  have hbca := balanced_unit_triangle_le hb.le hc.le ha.le hv hw hu hbal12
  have h01 := balanced_pair_inner ha hb hu hv hw hbal
  have h02 := balanced_pair_inner ha hc hu hw hv hbal02
  have h12 := balanced_pair_inner hb hc hv hw hu hbal12
  have hsum : ‖u + v + w‖ ^ 2 =
      3 + 2 * (⟪u, v⟫_ℝ + ⟪u, w⟫_ℝ + ⟪v, w⟫_ℝ) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu, hv, hw]
    ring
  have hfactor : a * b * c * (‖u + v + w‖ ^ 2 - 1) =
      -(a + b - c) * (a + c - b) * (b + c - a) := by
    rw [hsum, h01, h02, h12]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
    <;> ring
  have hprod : 0 ≤ (a + b - c) * (a + c - b) * (b + c - a) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr habc) (sub_nonneg.mpr hacb))
      (sub_nonneg.mpr hbca)
  have hmul : a * b * c * (‖u + v + w‖ ^ 2 - 1) ≤ 0 := by
    rw [hfactor]
    nlinarith
  have hsquare : ‖u + v + w‖ ^ 2 - 1 ≤ 0 :=
    (mul_nonpos_iff_of_pos_left (mul_pos (mul_pos ha hb) hc)).mp hmul
  nlinarith [norm_nonneg (u + v + w)]

theorem balanced_unit_triple_sum_norm_le_one {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < a + b + c)
    {u v w : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hbal : a • u + b • v + c • w = 0) : ‖u + v + w‖ ≤ 1 := by
  by_cases ha' : 0 < a
  · by_cases hb' : 0 < b
    · by_cases hc' : 0 < c
      · exact positive_balanced_unit_triple_sum_norm_le_one ha' hb' hc' hu hv hw hbal
      · have hc0 : c = 0 := le_antisymm (not_lt.mp hc') hc
        have huv := balanced_two_units_antipodal ha hb (by linarith) hu hv
          (by simpa [hc0] using hbal)
        simp [huv, hw]
    · have hb0 : b = 0 := le_antisymm (not_lt.mp hb') hb
      have huw := balanced_two_units_antipodal ha hc (by linarith) hu hw
        (by simpa [hb0] using hbal)
      have heq : u + v + w = v := by
        calc
          u + v + w = u + w + v := by abel
          _ = v := by rw [huw, zero_add]
      simp [heq, hv]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp ha') ha
    have hvw := balanced_two_units_antipodal hb hc (by linarith) hv hw
      (by simpa [ha0] using hbal)
    simpa [add_assoc, hvw, hu]

/-- Public finite-index API, including boundary barycentric weights. -/
theorem unit_triple_sum_norm_le_one (u : Fin 3 → E3)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin 3 → ℝ)
    (hβ : ∀ i, 0 ≤ β i) (hβsum : 0 < ∑ i, β i)
    (hbal : ∑ i, β i • u i = 0) : ‖∑ i, u i‖ ≤ 1 := by
  simpa [Fin.sum_univ_three, add_assoc] using
    balanced_unit_triple_sum_norm_le_one (hβ 0) (hβ 1) (hβ 2)
      (by simpa [Fin.sum_univ_three, add_assoc] using hβsum)
      (hu 0) (hu 1) (hu 2)
      (by simpa [Fin.sum_univ_three, add_assoc] using hbal)

end ShieldsKazarinoff
