import ShieldsKazarinoff.AngularBasic

/-!
# Analytic bounds for two supporting halfspaces

The statements are pointwise inequalities for actual unit vectors and
feasible points. The stronger reciprocal bound is proved by an explicit
dual vector, without differentiating a least-norm formula or assuming that
both constraints are active. This is an uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Halfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma thresholds_le_norm (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha : a ≤ ⟪u, z⟫_ℝ) (hb : b ≤ ⟪v, z⟫_ℝ) :
    a ≤ ‖z‖ ∧ b ≤ ‖z‖ ∧ a + b ≤ 2 * Angular.cosine u v * ‖z‖ := by
  have hA := real_inner_le_norm u z
  have hB := real_inner_le_norm v z
  rw [hu, one_mul] at hA
  rw [hv, one_mul] at hB
  have hn : ‖u + v‖ = 2 * Angular.cosine u v := by
    rw [Angular.cosine_eq_half_norm u v hu hv]
    ring
  have hsum' := real_inner_le_norm (u + v) z
  rw [inner_add_left, hn] at hsum'
  exact ⟨ha.trans hA, hb.trans hB, by linarith⟩

private lemma pair_bound_ordered (A B c q : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hq : 0 ≤ q)
    (haq : A ^ 2 ≤ q) (hsum : A ^ 2 + B ^ 2 ≤ 2 * c * q) :
    A ^ 2 + B ^ 2 - c * A * B ≤ q := by
  by_cases hsmall : B ≤ c * A
  · have h := mul_le_mul_of_nonneg_right hsmall hB
    nlinarith
  have hBc : 0 ≤ B - c * A := by linarith
  by_cases hcsmall : 2 * c ≤ 1
  · have h := mul_le_mul_of_nonneg_right hcsmall hq
    have hp : 0 ≤ c * A * B := by positivity
    nlinarith
  have hcpos : 0 < 2 * c := by linarith
  have h1 : 0 ≤ (2 * c - 1) * (B - c * A) * (A - B) :=
    mul_nonneg (mul_nonneg (by linarith) hBc) (sub_nonneg.mpr hBA)
  have h2 : 0 ≤ (1 - c) ^ 2 * A ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ (1 - c) * A * (B - c * A) :=
    mul_nonneg (mul_nonneg (by linarith) hA) hBc
  have hid : (2 * c - 1) * (A ^ 2 + B ^ 2) - 2 * c ^ 2 * A * B =
      -((2 * c - 1) * (B - c * A) * (A - B)) -
        (1 - c) ^ 2 * A ^ 2 - (1 - c) * A * (B - c * A) := by ring
  have hp : (2 * c - 1) * (A ^ 2 + B ^ 2) ≤ 2 * c ^ 2 * A * B := by
    linarith only [hid, h1, h2, h3]
  apply (mul_le_mul_left hcpos).mp
  nlinarith only [hsum, hp]

/-- The elementary pair inequality only needs the two endpoint bounds
and the bound obtained by adding the supporting inequalities. -/
theorem pair_scalar_bound (A B c q : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hq : 0 ≤ q) (haq : A ^ 2 ≤ q) (hbq : B ^ 2 ≤ q)
    (hsum : A ^ 2 + B ^ 2 ≤ 2 * c * q) :
    A ^ 2 + B ^ 2 - c * A * B ≤ q := by
  by_cases hBA : B ≤ A
  · exact pair_bound_ordered A B c q hA hB hBA hc hc1 hq haq hsum
  · have h := pair_bound_ordered B A c q hB hA (le_of_not_ge hBA)
      hc hc1 hq hbq (by simpa [add_comm] using hsum)
    nlinarith only [h]

/-- The lower bound used in the Shields codimension-two inequality. -/
theorem norm_ge_pair_bound (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ ⟪u, z⟫_ℝ) (hb : b ≤ ⟪v, z⟫_ℝ) :
    a + b - Angular.cosine u v * Real.sqrt a * Real.sqrt b ≤ ‖z‖ := by
  obtain ⟨haq, hbq, hsum⟩ := thresholds_le_norm u v z hu hv a b ha hb
  have h := pair_scalar_bound (Real.sqrt a) (Real.sqrt b) (Angular.cosine u v) ‖z‖
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Angular.cosine_nonneg _ _)
    (Angular.cosine_le_one _ _ hu hv) (norm_nonneg _)
    (by simpa only [Real.sq_sqrt ha0] using haq)
    (by simpa only [Real.sq_sqrt hb0] using hbq)
    (by simpa only [Real.sq_sqrt ha0, Real.sq_sqrt hb0] using hsum)
  simpa only [Real.sq_sqrt ha0, Real.sq_sqrt hb0] using h

private lemma reciprocal_ordered (u v z : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A)
    (ha : A ^ 2 ≤ ⟪u, z⟫_ℝ) (hb : B ^ 2 ≤ ⟪v, z⟫_ℝ)
    (hcpos : 0 < Angular.cosine u v) :
    A ^ 2 + B ^ 2 - 2 * A * B + A * B / Angular.cosine u v ≤ ‖z‖ := by
  let c := Angular.cosine u v
  have hc : 0 < c := hcpos
  have hc1 : c ≤ 1 := Angular.cosine_le_one _ _ hu hv
  obtain ⟨hqa, hqb, hsum⟩ := thresholds_le_norm u v z hu hv (A ^ 2) (B ^ 2) ha hb
  by_cases hcsmall : c ≤ 1 / 2
  · have hid : (A ^ 2 + B ^ 2) - 2 * c *
        (A ^ 2 + B ^ 2 - 2 * A * B + A * B / c) =
        (1 - 2 * c) * (A - B) ^ 2 := by
      field_simp [ne_of_gt hc]
      ring
    have hp : 0 ≤ (1 - 2 * c) * (A - B) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    apply (mul_le_mul_left (by positivity : 0 < 2 * c)).mp
    change A ^ 2 + B ^ 2 ≤ 2 * c * ‖z‖ at hsum
    linarith only [hid, hp, hsum]
  let t : ℝ := 1 - 1 / (2 * c)
  have ht : 0 < t := by
    dsimp [t]
    apply sub_pos.mpr
    apply (div_lt_one (by positivity : 0 < 2 * c)).mpr
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]
    have h := one_div_nonneg.mpr (show 0 ≤ 2 * c by positivity)
    linarith
  have htc : t + 1 ≤ 2 * c := by
    have hid : (2 * c - (t + 1)) * (2 * c) = (2 * c - 1) ^ 2 := by
      dsimp [t]
      field_simp [ne_of_gt hc]
      ring
    have hmul : 0 ≤ (2 * c - (t + 1)) * (2 * c) := by rw [hid]; positivity
    have hnonneg := nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 2 * c)
    linarith
  have htarget : A ^ 2 + B ^ 2 - 2 * A * B + A * B / c =
      A ^ 2 + B ^ 2 - 2 * t * A * B := by
    dsimp [t]
    field_simp [ne_of_gt hc]
    ring
  rw [htarget]
  by_cases hsmall : B ≤ 2 * t * A
  · have h := mul_le_mul_of_nonneg_right hsmall hB
    nlinarith only [h, hqa]
  have hBpos : 0 < B := by
    have hprod : 0 ≤ 2 * t * A := by positivity
    linarith
  have hApos : 0 < A := hBpos.trans_le hBA
  have hBtA : 0 ≤ B - t * A := by
    have hp : 0 ≤ t * A := mul_nonneg ht.le hA
    linarith
  have hAtB : 0 ≤ A - t * B := by
    have hp := mul_le_mul_of_nonneg_right ht1 hB
    linarith
  let l : ℝ := 1 - t * B / A
  let m : ℝ := 1 - t * A / B
  have hl : 0 ≤ l := by
    apply sub_nonneg.mpr
    apply (div_le_one hApos).mpr
    linarith only [hAtB]
  have hm : 0 ≤ m := by
    apply sub_nonneg.mpr
    apply (div_le_one hBpos).mpr
    linarith only [hBtA]
  let w : E := l • u + m • v
  have hGram : ⟪u, v⟫_ℝ = 2 * c ^ 2 - 1 := by
    have h := Angular.cosine_sq u v hu hv
    change 2 * c ^ 2 = 1 + ⟪u, v⟫_ℝ at h
    linarith
  have hw : ‖w‖ ^ 2 = l ^ 2 + m ^ 2 + 2 * (2 * c ^ 2 - 1) * l * m := by
    dsimp [w]
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hGram]
    ring
  have hpoly : t * (A + B) ^ 2 ≤ 4 * c ^ 2 * A * B := by
    have hrect := mul_nonneg hBtA hAtB
    have hsq : (t + 1) ^ 2 ≤ (2 * c) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htc)
        (show 0 ≤ 2 * c + (t + 1) by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg hA hB)
    nlinarith only [hrect, hmul]
  have hfactor : A ^ 2 * B ^ 2 * (‖w‖ ^ 2 - 1) =
      t * (A - B) ^ 2 * (t * (A + B) ^ 2 - 4 * c ^ 2 * A * B) := by
    rw [hw]
    dsimp [l, m, t]
    field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hc]
    ring
  have hnonpos : A ^ 2 * B ^ 2 * (‖w‖ ^ 2 - 1) ≤ 0 := by
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le (sq_nonneg _))
      (sub_nonpos.mpr hpoly)
  have hwsq : ‖w‖ ^ 2 ≤ 1 := by
    have h := nonpos_of_mul_nonpos_left hnonpos
      (mul_pos (sq_pos_of_pos hApos) (sq_pos_of_pos hBpos))
    linarith
  have hwnorm : ‖w‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg w) (by norm_num)).mp (by simpa using hwsq)
  have hdual : A ^ 2 + B ^ 2 - 2 * t * A * B ≤ ⟪w, z⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left ha hl
    have h2 := mul_le_mul_of_nonneg_left hb hm
    have hid : l * A ^ 2 + m * B ^ 2 = A ^ 2 + B ^ 2 - 2 * t * A * B := by
      dsimp [l, m]
      field_simp [ne_of_gt hApos, ne_of_gt hBpos]
      ring
    rw [← hid]
    simpa only [w, inner_add_left, real_inner_smul_left] using add_le_add h1 h2
  calc
    _ ≤ ⟪w, z⟫_ℝ := hdual
    _ ≤ ‖w‖ * ‖z‖ := real_inner_le_norm w z
    _ ≤ ‖z‖ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hwnorm (norm_nonneg z)

/-- The stronger halfspace inequality, including inactive constraints.
The only exceptional case is an antipodal pair, handled separately below. -/
theorem norm_ge_reciprocal_bound (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ ⟪u, z⟫_ℝ) (hb : b ≤ ⟪v, z⟫_ℝ)
    (hc : 0 < Angular.cosine u v) :
    a + b - 2 * Real.sqrt a * Real.sqrt b +
      Real.sqrt a * Real.sqrt b / Angular.cosine u v ≤ ‖z‖ := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = a := Real.sq_sqrt ha0
  have hB2 : B ^ 2 = b := Real.sq_sqrt hb0
  by_cases hBA : B ≤ A
  · have h := reciprocal_ordered u v z hu hv A B hA hB hBA
      (by rwa [hA2]) (by rwa [hB2]) hc
    simpa only [hA2, hB2, A, B] using h
  · have h := reciprocal_ordered v u z hv hu B A hB hA (le_of_not_ge hBA)
      (by rwa [hB2]) (by rwa [hA2]) (by rwa [Angular.cosine_symm])
    rw [hA2, hB2, Angular.cosine_symm v u] at h
    dsimp [A, B] at h
    convert h using 1 <;> ring

lemma zero_cosine_forces_zero_thresholds (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ ⟪u, z⟫_ℝ) (hb : b ≤ ⟪v, z⟫_ℝ)
    (hc : Angular.cosine u v = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨_, _, hsum⟩ := thresholds_le_norm u v z hu hv a b ha hb
  rw [hc, mul_zero, zero_mul] at hsum
  constructor <;> linarith

/-- A deliberately rational lower bound in the obtuse case.  Projecting
the second normal orthogonally to the first removes the first constraint. -/
theorem norm_gt_obtuse_bound (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a : ℝ) (ha : 0 < a) (huz : 0 ≤ ⟪u, z⟫_ℝ) (hvz : a ≤ ⟪v, z⟫_ℝ)
    (huv : ⟪u, v⟫_ℝ < -(7 / 18)) : (697 / 648 : ℝ) * a < ‖z‖ := by
  let s : ℝ := ⟪u, v⟫_ℝ
  let w : E := v - s • u
  have hs : s < -(7 / 18) := huv
  have hnorm : ‖w‖ ^ 2 = 1 - s ^ 2 := by
    have h := norm_sub_sq_real v (s • u)
    rw [norm_smul, Real.norm_eq_abs, hu, hv, mul_one,
      inner_smul_right, real_inner_comm u v] at h
    rw [sq_abs] at h
    change ‖v - s • u‖ ^ 2 = 1 - s ^ 2
    change ‖v - s • u‖ ^ 2 = 1 ^ 2 - 2 * (s * s) + s ^ 2 at h
    nlinarith only [h]
  have hnsmall : ‖w‖ < (648 / 697 : ℝ) := by
    nlinarith [norm_nonneg w, sq_nonneg (s + 7 / 18), sq_nonneg (‖w‖ - 648 / 697)]
  have hdual : a ≤ ⟪w, z⟫_ℝ := by
    rw [w, inner_sub_left, real_inner_smul_left]
    have hp : s * ⟪u, z⟫_ℝ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) huz
    linarith
  have hzpos : 0 < ‖z‖ := by
    have h := real_inner_le_norm v z
    rw [hv, one_mul] at h
    linarith
  have hcs := real_inner_le_norm w z
  have hstrict := mul_lt_mul_of_pos_right hnsmall hzpos
  nlinarith only [hdual, hcs, hstrict]

theorem infDist_ge_pair_bound (K : Set E) (hne : K.Nonempty)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∀ z ∈ K, a ≤ ⟪u, z⟫_ℝ) (hb : ∀ z ∈ K, b ≤ ⟪v, z⟫_ℝ) :
    a + b - Angular.cosine u v * Real.sqrt a * Real.sqrt b ≤ Metric.infDist 0 K := by
  apply (Metric.le_infDist hne).mpr
  intro z hz
  simpa only [dist_zero_left] using norm_ge_pair_bound u v z hu hv a b ha0 hb0
    (ha z hz) (hb z hz)

theorem infDist_ge_reciprocal_bound (K : Set E) (hne : K.Nonempty)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∀ z ∈ K, a ≤ ⟪u, z⟫_ℝ) (hb : ∀ z ∈ K, b ≤ ⟪v, z⟫_ℝ)
    (hc : 0 < Angular.cosine u v) :
    a + b - 2 * Real.sqrt a * Real.sqrt b +
      Real.sqrt a * Real.sqrt b / Angular.cosine u v ≤ Metric.infDist 0 K := by
  apply (Metric.le_infDist hne).mpr
  intro z hz
  simpa only [dist_zero_left] using norm_ge_reciprocal_bound u v z hu hv a b ha0 hb0
    (ha z hz) (hb z hz) hc

end ShieldsKazarinoff.Halfspace
