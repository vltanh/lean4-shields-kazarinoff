import ShieldsKazarinoff.Common

/-!
# A three-generator planar cone reduction

Uncompiled draft.  This is the elementary conic Carathéodory step needed in
the circumcenter case.  A nonzero linear relation is subtracted until one
nonnegative coefficient vanishes.
-/

noncomputable section
open Set Finset Module
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma planar_triple_not_independent (axis : E3) (W : Fin 3 → E3)
    (haxis : ‖axis‖ = 1) (hWaxis : ∀ j, ⟪W j, axis⟫_ℝ = 0) :
    ¬ LinearIndependent ℝ W := by
  intro h
  let b : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank h (by simp [E3])
  have hrepr : (∑ i, b.repr axis i • W i) = axis := by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr axis
  have hinner := congrArg (fun X : E3 => ⟪X, axis⟫_ℝ) hrepr
  simp only [sum_inner, real_inner_smul_left, hWaxis, mul_zero, Finset.sum_const_zero,
    real_inner_self_eq_norm_sq, haxis, one_pow] at hinner
  norm_num at hinner

lemma positive_linear_relation_of_dependent (W : Fin 3 → E3)
    (hW : ¬ LinearIndependent ℝ W) :
    ∃ γ : Fin 3 → ℝ, (∑ i, γ i • W i) = 0 ∧ ∃ i, 0 < γ i := by
  obtain ⟨γ, hγ, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hW
  by_cases hp : ∃ i, 0 < γ i
  · exact ⟨γ, hγ, hp⟩
  · refine ⟨fun i => -γ i, ?_, j, ?_⟩
    · simpa [neg_smul, ← Finset.sum_neg_distrib] using congrArg Neg.neg hγ
    · have hjle : γ j ≤ 0 := le_of_not_gt (fun h => hp ⟨j, h⟩)
      have hjlt : γ j < 0 := lt_of_le_of_ne hjle hj
      linarith

/-- Any conic combination of three linearly dependent vectors has a
nonnegative representation with at least one zero coefficient. -/
theorem sparse_conic_weights (W : Fin 3 → E3) (α : Fin 3 → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hW : ¬ LinearIndependent ℝ W) :
    ∃ β : Fin 3 → ℝ, (∀ i, 0 ≤ β i) ∧ (∃ i, β i = 0) ∧
      (∑ i, β i • W i) = ∑ i, α i • W i := by
  classical
  obtain ⟨γ, hγ, j, hj⟩ := positive_linear_relation_of_dependent W hW
  let I : Finset (Fin 3) := Finset.univ.filter fun i => 0 < γ i
  have hI : I.Nonempty := ⟨j, by simp [I, hj]⟩
  obtain ⟨k, hk, hmin⟩ := I.exists_min_image (fun i => α i / γ i) hI
  have hγk : 0 < γ k := (Finset.mem_filter.mp hk).2
  let τ := α k / γ k
  have hτ : 0 ≤ τ := div_nonneg (hα k) hγk.le
  let β : Fin 3 → ℝ := fun i => α i - τ * γ i
  refine ⟨β, ?_, ⟨k, ?_⟩, ?_⟩
  · intro i
    change 0 ≤ α i - τ * γ i
    by_cases hi : 0 < γ i
    · have hcomp : τ ≤ α i / γ i := hmin i (by simp [I, hi])
      exact sub_nonneg.mpr ((le_div_iff₀ hi).mp hcomp)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hτ (not_lt.mp hi)).trans (hα i))
  · dsimp [β, τ]
    rw [div_mul_cancel₀ _ (ne_of_gt hγk), sub_self]
  · simp only [β, sub_smul, mul_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hγ, smul_zero, sub_zero]

theorem planar_sparse_weights (axis : E3) (W : Fin 3 → E3) {X : E3}
    (haxis : ‖axis‖ = 1) (hWaxis : ∀ j, ⟪W j, axis⟫_ℝ = 0)
    (hX : X ∈ convexHull ℝ (Set.range W)) :
    ∃ β : Fin 3 → ℝ, (∀ i, 0 ≤ β i) ∧ (∃ i, β i = 0) ∧
      (∑ i, β i • W i) = X := by
  have hX' : X ∈ convexHull ℝ (W '' Set.univ) := by simpa using hX
  obtain ⟨α, hα, _, _, hsum⟩ := indexedHull_barycentric W Set.univ hX'
  obtain ⟨β, hβ, hz, hβsum⟩ :=
    sparse_conic_weights W α hα (planar_triple_not_independent axis W haxis hWaxis)
  exact ⟨β, hβ, hz, hβsum.trans hsum⟩

/-- The two-generator calculation, including exclusion of equality. -/
theorem two_generator_circle_projection (v U W Z : E3) {R t α β : ℝ}
    (hv : v ≠ 0) (hR : 0 ≤ R) (hU : ‖U‖ = R) (hW : ‖W‖ = R) (hZ : ‖Z‖ = R)
    (hUZ : U ≠ Z) (hWZ : W ≠ Z) (ht : 0 < t) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : α • U + β • W = -t • v) :
    ⟪v, U + W + Z⟫_ℝ < ‖v‖ * R := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hRpos : 0 < R := by
    by_contra! hn
    have hR0 : R = 0 := le_antisymm hn hR
    have hu0 : U = 0 := norm_eq_zero.mp (hU.trans hR0)
    have hz0 : Z = 0 := norm_eq_zero.mp (hZ.trans hR0)
    exact hUZ (hu0.trans hz0.symm)
  have hsum : 0 < α + β := by
    by_contra! hn
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have heq : (-t) • v = 0 := by simpa [hα0, hβ0] using hcomb.symm
    exact hv ((smul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr (ne_of_gt ht)))
  have hinner : -R ^ 2 ≤ ⟪U, W⟫_ℝ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm U W)
    rw [hU, hW] at h
    nlinarith
  have hdot : -t * ⟪v, U + W⟫_ℝ =
      (α + β) * (R ^ 2 + ⟪U, W⟫_ℝ) := by
    have h := congrArg (fun X : E3 => ⟪X, U + W⟫_ℝ) hcomb
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hU, hW, real_inner_comm U W] at h
    nlinarith only [h]
  have hpair : ⟪v, U + W⟫_ℝ ≤ 0 := by
    have hp : 0 ≤ (α + β) * (R ^ 2 + ⟪U, W⟫_ℝ) :=
      mul_nonneg hsum.le (by linarith)
    have hn : t * ⟪v, U + W⟫_ℝ ≤ 0 := by linarith
    exact (mul_nonpos_iff_of_pos_left ht).mp hn
  have hthird : ⟪v, Z⟫_ℝ ≤ ‖v‖ * R := by
    simpa [hZ] using real_inner_le_norm v Z
  by_contra! hfail
  rw [inner_add_right] at hfail
  have hpair0 : ⟪v, U + W⟫_ℝ = 0 := by linarith
  have hthird_eq : ⟪v, Z⟫_ℝ = ‖v‖ * R := by linarith
  have hgram : R ^ 2 + ⟪U, W⟫_ℝ = 0 := by
    rw [hpair0, mul_zero] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left (ne_of_gt hsum)
  have hUW : U + W = 0 := by
    have hn := norm_add_sq_real U W
    rw [hU, hW] at hn
    have hnorm : ‖U + W‖ = 0 := by nlinarith [norm_nonneg (U + W)]
    exact norm_eq_zero.mp hnorm
  have hWU : W = -U := eq_neg_of_add_eq_zero_right hUW
  have hparallel : R • v = ‖v‖ • Z := by
    have h := inner_eq_norm_mul_iff_real.mp (show ⟪v, Z⟫_ℝ = ‖v‖ * ‖Z‖ by
      simpa [hZ] using hthird_eq)
    simpa [hZ] using h
  have hpairvec : (α - β) • U = -t • v := by
    rw [hWU] at hcomb
    simpa [sub_smul, smul_neg, sub_eq_add_neg] using hcomb
  have hnormpair : |α - β| * R = t * ‖v‖ := by
    have h := congrArg (fun X : E3 => ‖X‖) hpairvec
    simpa [norm_smul, Real.norm_eq_abs, hU, abs_neg, abs_of_pos ht] using h
  have hscaled : (R * (α - β)) • U = -(t * ‖v‖) • Z := by
    calc
      (R * (α - β)) • U = R • ((α - β) • U) := by rw [smul_smul]
      _ = R • (-t • v) := by rw [hpairvec]
      _ = -t • (R • v) := by simp [smul_smul, mul_comm]
      _ = -t • (‖v‖ • Z) := by rw [hparallel]
      _ = -(t * ‖v‖) • Z := by simp [smul_smul]
  have hT : 0 < t * ‖v‖ := mul_pos ht hvn
  by_cases hd : 0 ≤ α - β
  · rw [abs_of_nonneg hd] at hnormpair
    have heq : R * (α - β) = t * ‖v‖ := by nlinarith only [hnormpair]
    rw [heq] at hscaled
    have hz : (t * ‖v‖) • (U + Z) = 0 := by
      rw [smul_add, hscaled]
      simp [neg_smul]
    have hUZ0 : U + Z = 0 := (smul_eq_zero.mp hz).resolve_left (ne_of_gt hT)
    have hZU : Z = -U := eq_neg_of_add_eq_zero_right hUZ0
    exact hWZ (hWU.trans hZU.symm)
  · rw [abs_of_neg (lt_of_not_ge hd)] at hnormpair
    have heq : R * (α - β) = -(t * ‖v‖) := by nlinarith only [hnormpair]
    rw [heq] at hscaled
    exact hUZ (smul_right_injective (neg_ne_zero.mpr (ne_of_gt hT)) hscaled)

end ShieldsKazarinoff
