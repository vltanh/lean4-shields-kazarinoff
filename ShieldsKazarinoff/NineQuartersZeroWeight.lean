import ShieldsKazarinoff.NineQuartersGeometry

/-!
# Strict nine-quarters bound at a zero balancing weight

The pair costs in this file have actual feasible witnesses of the stated
norms. If a nonnegative normalized enclosing balance has a zero coefficient,
the six pair costs are strictly greater than nine quarters of the positive
total height.

The core triple is bounded by swapped balancing-vector certificates. Zero
coefficients in that triple are handled without division. Equality in the
four-point scalar assembly would make every height and every star cost
equal to the same positive number. The feasible star witnesses would then
force all three core normals to have inner product one with the last
normal, contradicting their balance.

Complete source-only proof draft. No compilation, elaboration, build, test,
or CI was run. There are no admitted goals, custom axioms, or numerical
proof premises.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.NineQuarters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma reciprocal_pair_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a / b + b / a := by
  calc
    (2 : ℝ) ≤ (a ^ 2 + b ^ 2) / (a * b) := by
      apply (le_div_iff₀ (mul_pos ha hb)).2
      nlinarith [sq_nonneg (a - b)]
    _ = a / b + b / a := by
      field_simp [ne_of_gt ha, ne_of_gt hb] <;> ring

/-- This algebraic core also allows zero balancing coefficients. The
original and swapped inequalities are retained to handle those endpoints. -/
private lemma three_weight_scalar_bound
    (a b c A B C p q r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hAp : A ≤ p) (hBp : B ≤ p)
    (hAq : A ≤ q) (hCq : C ≤ q)
    (hBr : B ≤ r) (hCr : C ≤ r)
    (hab : a * A + b * B ≤ c * p)
    (hba : b * A + a * B ≤ c * p)
    (hac : a * A + c * C ≤ b * q)
    (hca : c * A + a * C ≤ b * q)
    (hbc : b * B + c * C ≤ a * r)
    (hcb : c * B + b * C ≤ a * r) :
    2 * (A + B + C) ≤ p + q + r := by
  by_cases haz : a = 0
  · subst a
    have hsum : b + c = 1 := by linarith [hs]
    have hmul : (b + c) * (B + C) ≤ 0 := by nlinarith only [hbc, hcb]
    rw [hsum, one_mul] at hmul
    have hBz : B = 0 := by linarith
    have hCz : C = 0 := by linarith
    rw [hBz, hCz]
    linarith
  by_cases hbz : b = 0
  · subst b
    have hsum : a + c = 1 := by linarith [hs]
    have hmul : (a + c) * (A + C) ≤ 0 := by nlinarith only [hac, hca]
    rw [hsum, one_mul] at hmul
    have hAz : A = 0 := by linarith
    have hCz : C = 0 := by linarith
    rw [hAz, hCz]
    linarith
  by_cases hcz : c = 0
  · subst c
    have hsum : a + b = 1 := by linarith [hs]
    have hmul : (a + b) * (A + B) ≤ 0 := by nlinarith only [hab, hba]
    rw [hsum, one_mul] at hmul
    have hAz : A = 0 := by linarith
    have hBz : B = 0 := by linarith
    rw [hAz, hBz]
    linarith
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hbz)
  have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hcz)
  have hp' : (b * A + a * B) / c ≤ p :=
    (div_le_iff₀ hcp).2 (by simpa only [mul_comm] using hba)
  have hq' : (c * A + a * C) / b ≤ q :=
    (div_le_iff₀ hbp).2 (by simpa only [mul_comm] using hca)
  have hr' : (c * B + b * C) / a ≤ r :=
    (div_le_iff₀ hap).2 (by simpa only [mul_comm] using hcb)
  have hA' := mul_le_mul_of_nonneg_right (reciprocal_pair_ge_two b c hbp hcp) hA
  have hB' := mul_le_mul_of_nonneg_right (reciprocal_pair_ge_two a c hap hcp) hB
  have hC' := mul_le_mul_of_nonneg_right (reciprocal_pair_ge_two a b hap hbp) hC
  calc
    2 * (A + B + C) ≤
        (b / c + c / b) * A + (a / c + c / a) * B +
          (a / b + b / a) * C := by linarith
    _ = (b * A + a * B) / c + (c * A + a * C) / b +
          (c * B + b * C) / a := by ring
    _ ≤ p + q + r := add_le_add (add_le_add hp' hq') hr'

/-- A balanced third unit vector identifies the pair norm with its third
coefficient. Original and swapped Cauchy certificates remain valid at zero. -/
private lemma three_balance_pair_bounds
    (u v w z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (a b c A B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbal : a • u + b • v + c • w = 0)
    (hA : A ≤ ⟪u, z⟫_ℝ) (hB : B ≤ ⟪v, z⟫_ℝ) :
    a * A + b * B ≤ c * ‖z‖ ∧ b * A + a * B ≤ c * ‖z‖ := by
  have hpair : a • u + b • v = -(c • w) := eq_neg_of_add_eq_zero_left hbal
  have hnorm : ‖a • u + b • v‖ = c := by
    rw [hpair, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hw, mul_one]
  have hswap : ‖b • u + a • v‖ = c :=
    (swapped_norm u v hu hv a b).trans hnorm
  constructor
  · have hcs := real_inner_le_norm (a • u + b • v) z
    rw [hnorm] at hcs
    simp only [inner_add_left, real_inner_smul_left] at hcs
    exact (add_le_add (mul_le_mul_of_nonneg_left hA ha)
      (mul_le_mul_of_nonneg_left hB hb)).trans hcs
  · have hcs := real_inner_le_norm (b • u + a • v) z
    rw [hswap] at hcs
    simp only [inner_add_left, real_inner_smul_left] at hcs
    exact (add_le_add (mul_le_mul_of_nonneg_left hA hb)
      (mul_le_mul_of_nonneg_left hB ha)).trans hcs

private lemma core_three_bound
    (u : Fin 4 → E) (a h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hh : ∀ i, 0 ≤ h i) (hq : ∀ i j, 0 ≤ q i j)
    (hfeas : ∀ i j, i ≠ j → ∃ z : E,
      ‖z‖ = q i j ∧ h i ≤ ⟪u i, z⟫_ℝ ∧ h j ≤ ⟪u j, z⟫_ℝ)
    (ha3 : a 3 = 0) :
    2 * (h 0 + h 1 + h 2) ≤ q 0 1 + q 0 2 + q 1 2 := by
  have hs3 : a 0 + a 1 + a 2 = 1 := by
    simpa only [Fin.sum_univ_four, ha3, add_zero] using hs
  have hb3 : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 = 0 := by
    simpa only [Fin.sum_univ_four, ha3, zero_smul, add_zero] using hb
  obtain ⟨z01, hz01, h01i, h01j⟩ := hfeas 0 1 (by decide)
  obtain ⟨z02, hz02, h02i, h02j⟩ := hfeas 0 2 (by decide)
  obtain ⟨z12, hz12, h12i, h12j⟩ := hfeas 1 2 (by decide)
  have h01 := Halfspace.thresholds_le_norm (u 0) (u 1) z01
    (hu 0) (hu 1) (h 0) (h 1) h01i h01j
  have h02 := Halfspace.thresholds_le_norm (u 0) (u 2) z02
    (hu 0) (hu 2) (h 0) (h 2) h02i h02j
  have h12 := Halfspace.thresholds_le_norm (u 1) (u 2) z12
    (hu 1) (hu 2) (h 1) (h 2) h12i h12j
  rw [hz01] at h01
  rw [hz02] at h02
  rw [hz12] at h12
  have hp01 := three_balance_pair_bounds (u 0) (u 1) (u 2) z01
    (hu 0) (hu 1) (hu 2) (a 0) (a 1) (a 2) (h 0) (h 1)
    (ha 0) (ha 1) (ha 2) hb3 h01i h01j
  have hp02 := three_balance_pair_bounds (u 0) (u 2) (u 1) z02
    (hu 0) (hu 2) (hu 1) (a 0) (a 2) (a 1) (h 0) (h 2)
    (ha 0) (ha 2) (ha 1)
    (by simpa only [add_assoc, add_comm, add_left_comm] using hb3) h02i h02j
  have hp12 := three_balance_pair_bounds (u 1) (u 2) (u 0) z12
    (hu 1) (hu 2) (hu 0) (a 1) (a 2) (a 0) (h 1) (h 2)
    (ha 1) (ha 2) (ha 0)
    (by simpa only [add_assoc, add_comm, add_left_comm] using hb3) h12i h12j
  rw [hz01] at hp01
  rw [hz02] at hp02
  rw [hz12] at hp12
  exact three_weight_scalar_bound (a 0) (a 1) (a 2) (h 0) (h 1) (h 2)
    (q 0 1) (q 0 2) (q 1 2) (ha 0) (ha 1) (ha 2) hs3
    (hh 0) (hh 1) (hh 2) (hq 0 1) (hq 0 2) (hq 1 2)
    h01.1 h01.2.1 h02.1 h02.2.1 h12.1 h12.2.1
    hp01.1 hp01.2 hp02.1 hp02.2 hp12.1 hp12.2

/-- Two unit normals that both attain the positive norm of the same
feasible point have inner product one. -/
private lemma unit_inner_eq_one_of_common_attainment
    (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (t : ℝ) (ht : 0 < t) (hz : ‖z‖ = t)
    (huz : t ≤ ⟪u, z⟫_ℝ) (hvz : t ≤ ⟪v, z⟫_ℝ) :
    ⟪u, v⟫_ℝ = 1 := by
  have hcs := real_inner_le_norm (u + v) z
  rw [inner_add_left, hz] at hcs
  have hmul : (2 : ℝ) * t ≤ ‖u + v‖ * t := by linarith
  have hnorm_ge : (2 : ℝ) ≤ ‖u + v‖ := (mul_le_mul_right ht).mp hmul
  have hnorm_le : ‖u + v‖ ≤ (2 : ℝ) := by
    calc
      ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
      _ = 2 := by rw [hu, hv]; norm_num
  have hnorm : ‖u + v‖ = (2 : ℝ) := le_antisymm hnorm_le hnorm_ge
  have hsquare := norm_add_sq_real u v
  rw [hnorm, hu, hv] at hsquare
  nlinarith only [hsquare]

private theorem pairSum_gt_nine_quarters_of_zero_three
    (u : Fin 4 → E) (a h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hh : ∀ i, 0 ≤ h i) (hhpos : 0 < ∑ i, h i)
    (hq : ∀ i j, 0 ≤ q i j) (hqsymm : ∀ i j, q i j = q j i)
    (hfeas : ∀ i j, i ≠ j → ∃ z : E,
      ‖z‖ = q i j ∧ h i ≤ ⟪u i, z⟫_ℝ ∧ h j ≤ ⟪u j, z⟫_ℝ)
    (ha3 : a 3 = 0) :
    (9 / 4 : ℝ) * (∑ i, h i) < FiniteGeometry.pairSum q := by
  have hcore := core_three_bound u a h q hu ha hs hb hh hq hfeas ha3
  obtain ⟨z03, hz03, h03i, h03j⟩ := hfeas 0 3 (by decide)
  obtain ⟨z13, hz13, h13i, h13j⟩ := hfeas 1 3 (by decide)
  obtain ⟨z23, hz23, h23i, h23j⟩ := hfeas 2 3 (by decide)
  have h03 := Halfspace.thresholds_le_norm (u 0) (u 3) z03
    (hu 0) (hu 3) (h 0) (h 3) h03i h03j
  have h13 := Halfspace.thresholds_le_norm (u 1) (u 3) z13
    (hu 1) (hu 3) (h 1) (h 3) h13i h13j
  have h23 := Halfspace.thresholds_le_norm (u 2) (u 3) z23
    (hu 2) (hu 3) (h 2) (h 3) h23i h23j
  rw [hz03] at h03
  rw [hz13] at h13
  rw [hz23] at h23
  by_contra hnot
  have hupper : FiniteGeometry.pairSum q ≤ (9 / 4 : ℝ) * (∑ i, h i) :=
    le_of_not_gt hnot
  rw [FiniteGeometry.pairSum_fin_four q hqsymm, Fin.sum_univ_four] at hupper
  let S := h 0 + h 1 + h 2
  let T := q 0 3 + q 1 3 + q 2 3
  let C := q 0 1 + q 0 2 + q 1 2
  have hC : 2 * S ≤ C := hcore
  have hTS : S ≤ T := by
    dsimp [S, T]
    linarith [h03.1, h13.1, h23.1]
  have hTt : 3 * h 3 ≤ T := by
    dsimp [T]
    linarith [h03.2.1, h13.2.1, h23.2.1]
  have hCT : C + T ≤ (9 / 4 : ℝ) * (S + h 3) := by
    dsimp [C, T, S]
    linarith only [hupper]
  have hSt : S = 3 * h 3 := by linarith only [hC, hTS, hTt, hCT]
  have hT : T = 3 * h 3 := by linarith only [hC, hTt, hCT, hSt]
  have htotal : 0 < S + h 3 := by
    simpa only [S, Fin.sum_univ_four] using hhpos
  have ht : 0 < h 3 := by linarith only [htotal, hSt]
  have hstar : q 0 3 + q 1 3 + q 2 3 = 3 * h 3 := hT
  have hq03 : q 0 3 = h 3 := by
    linarith only [hstar, h03.2.1, h13.2.1, h23.2.1]
  have hq13 : q 1 3 = h 3 := by
    linarith only [hstar, h03.2.1, h13.2.1, h23.2.1]
  have hq23 : q 2 3 = h 3 := by
    linarith only [hstar, h03.2.1, h13.2.1, h23.2.1]
  have hsumh : h 0 + h 1 + h 2 = 3 * h 3 := hSt
  have hh0 : h 0 = h 3 := by
    linarith only [hsumh, h03.1, h13.1, h23.1, hq03, hq13, hq23]
  have hh1 : h 1 = h 3 := by
    linarith only [hsumh, h03.1, h13.1, h23.1, hq03, hq13, hq23]
  have hh2 : h 2 = h 3 := by
    linarith only [hsumh, h03.1, h13.1, h23.1, hq03, hq13, hq23]
  have hi03 : ⟪u 0, u 3⟫_ℝ = 1 :=
    unit_inner_eq_one_of_common_attainment (u 0) (u 3) z03
      (hu 0) (hu 3) (h 3) ht (hz03.trans hq03)
      (by simpa only [hh0] using h03i) h03j
  have hi13 : ⟪u 1, u 3⟫_ℝ = 1 :=
    unit_inner_eq_one_of_common_attainment (u 1) (u 3) z13
      (hu 1) (hu 3) (h 3) ht (hz13.trans hq13)
      (by simpa only [hh1] using h13i) h13j
  have hi23 : ⟪u 2, u 3⟫_ℝ = 1 :=
    unit_inner_eq_one_of_common_attainment (u 2) (u 3) z23
      (hu 2) (hu 3) (h 3) ht (hz23.trans hq23)
      (by simpa only [hh2] using h23i) h23j
  have hs3 : a 0 + a 1 + a 2 = 1 := by
    simpa only [Fin.sum_univ_four, ha3, add_zero] using hs
  have hb3 : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 = 0 := by
    simpa only [Fin.sum_univ_four, ha3, zero_smul, add_zero] using hb
  have hinner := congrArg (fun v : E => ⟪v, u 3⟫_ℝ) hb3
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
    hi03, hi13, hi23, mul_one] at hinner
  linarith only [hs3, hinner]

/-- Actual feasible pair witnesses rule out equality at nine quarters
whenever some coefficient of the enclosing balance vanishes. -/
theorem pairSum_gt_nine_quarters_of_zero_weight
    (u : Fin 4 → E) (a h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hh : ∀ i, 0 ≤ h i) (hhpos : 0 < ∑ i, h i)
    (hq : ∀ i j, 0 ≤ q i j) (hqsymm : ∀ i j, q i j = q j i)
    (hfeas : ∀ i j, i ≠ j → ∃ z : E,
      ‖z‖ = q i j ∧ h i ≤ ⟪u i, z⟫_ℝ ∧ h j ≤ ⟪u j, z⟫_ℝ)
    (hzero : ∃ k, a k = 0) :
    (9 / 4 : ℝ) * (∑ i, h i) < FiniteGeometry.pairSum q := by
  classical
  obtain ⟨k, hk⟩ := hzero
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (3 : Fin 4) k
  have hσ3 : σ 3 = k := by simp [σ]
  have hs' : (∑ i, a (σ i)) = 1 := (Equiv.sum_comp σ a).trans hs
  have hb' : (∑ i, a (σ i) • u (σ i)) = 0 :=
    (Equiv.sum_comp σ (fun i => a i • u i)).trans hb
  have hhpos' : 0 < ∑ i, h (σ i) := by
    rw [Equiv.sum_comp σ h]
    exact hhpos
  have hfeas' : ∀ i j, i ≠ j → ∃ z : E,
      ‖z‖ = q (σ i) (σ j) ∧ h (σ i) ≤ ⟪u (σ i), z⟫_ℝ ∧
        h (σ j) ≤ ⟪u (σ j), z⟫_ℝ := by
    intro i j hij
    exact hfeas (σ i) (σ j) (fun heq => hij (σ.injective heq))
  have ha3' : a (σ 3) = 0 := by simpa only [hσ3] using hk
  have hresult := pairSum_gt_nine_quarters_of_zero_three
    (fun i => u (σ i)) (fun i => a (σ i)) (fun i => h (σ i))
    (fun i j => q (σ i) (σ j))
    (fun i => hu (σ i)) (fun i => ha (σ i)) hs' hb'
    (fun i => hh (σ i)) hhpos'
    (fun i j => hq (σ i) (σ j)) (fun i j => hqsymm (σ i) (σ j))
    hfeas' ha3'
  rw [Equiv.sum_comp σ h, pairSum_permute q σ] at hresult
  exact hresult

end ShieldsKazarinoff.NineQuarters
