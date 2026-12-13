module

public import ShieldsKazarinoff.DeficitGram
public import ShieldsKazarinoff.DeficitSymmetry

/-!
# Nonpositive untruncated caps

The scalar estimate for a nonpositive untruncated cap gives the uniform
bound `‖repair‖² ≤ 17/18`. Sorting uses a permutation, scale invariance,
and the symmetric formula for the coefficients.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace DeficitExceptional

lemma ratio_sum_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a / b + b / a := by
  have hid : a / b + b / a = (a ^ 2 + b ^ 2) / (a * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hid]
  apply (le_div_iff₀ (mul_pos ha hb)).2
  nlinarith [sq_nonneg (a - b)]

lemma truncated_cap_le (T : ℝ) (hT : 2 ≤ T) :
    max 0 (kappa - T) ≤ kappa - 2 := by
  exact max_le (by linarith [kappa_gt_two]) (by linarith)

lemma two_caps_square_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ (5 : ℝ) / 6) (hb' : b ≤ (5 : ℝ) / 6)
    (hs : a + b ≤ (4 : ℝ) / 3) : a ^ 2 + b ^ 2 ≤ (17 : ℝ) / 18 := by
  by_cases hsmall : a + b ≤ (5 : ℝ) / 6
  · have hprod := mul_nonneg ha hb
    have hsum := mul_nonneg (sub_nonneg.mpr hsmall)
      (show 0 ≤ 5 / 6 + (a + b) by linarith)
    nlinarith only [hprod, hsum]
  · have hlarge : (5 : ℝ) / 6 ≤ a + b := le_of_not_ge hsmall
    have hprod := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
    have hsum := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ a + b - 1 / 3 by linarith)
    nlinarith only [hprod, hsum]

def capLeft (_r b : ℝ) : ℝ := max 0 (kappa - (b + 1 / b))
def capRight (r b : ℝ) : ℝ := max 0 (kappa - (r / b + b / r))

lemma sorted_cap_sum_lt (r b : ℝ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (_hbr : b ≤ r) (hinactive : kappa ≤ r + 1 / r) :
    capLeft r b + capRight r b < (4 : ℝ) / 3 := by
  have hrpos : 0 < r := by linarith
  have hbpos : 0 < b := by linarith
  have hleft : capLeft r b ≤ kappa - 2 := by
    apply truncated_cap_le
    simpa using ratio_sum_ge_two b 1 hbpos (by norm_num)
  have hright : capRight r b ≤ kappa - 2 :=
    truncated_cap_le _ (ratio_sum_ge_two r b hrpos hbpos)
  by_cases hL : 0 < kappa - (b + 1 / b)
  · by_cases hR : 0 < kappa - (r / b + b / r)
    · let p : ℝ := (1 + 1 / r) * b
      let q : ℝ := (1 + r) / b
      have hp : 0 < p := by dsimp [p]; positivity
      have hq : 0 < q := by dsimp [q]; positivity
      have hpq : p * q = r + 2 + 1 / r := by
        dsimp [p, q]
        field_simp [ne_of_gt hrpos, ne_of_gt hbpos]
        ring
      have hprod : kappa + 2 ≤ p * q := by rw [hpq]; linarith
      have hsum : capLeft r b + capRight r b = 2 * kappa - (p + q) := by
        rw [capLeft, capRight, max_eq_right (le_of_lt hL), max_eq_right (le_of_lt hR)]
        dsimp [p, q]
        field_simp [ne_of_gt hrpos, ne_of_gt hbpos]
        ring
      have hgap : (2 * kappa - (4 : ℝ) / 3) ^ 2 < 4 * (kappa + 2) := by
        dsimp [kappa]
        nlinarith [sqrt_two_sq, sqrt_two_gt_seven_fifths]
      rw [hsum]
      by_contra hbad
      have hupper : p + q ≤ 2 * kappa - (4 : ℝ) / 3 := by linarith
      have hsq := mul_nonneg (sub_nonneg.mpr hupper)
        (show 0 ≤ (2 * kappa - 4 / 3) + (p + q) by linarith)
      nlinarith [sq_nonneg (p - q)]
    · have hz : capRight r b = 0 := max_eq_left (le_of_not_gt hR)
      rw [hz, add_zero]
      linarith [cap_bound_lt_five_sixths]
  · have hz : capLeft r b = 0 := max_eq_left (le_of_not_gt hL)
    rw [hz, zero_add]
    linarith [cap_bound_lt_five_sixths]

lemma sorted_caps_square_bound (r b : ℝ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hbr : b ≤ r) (hinactive : kappa ≤ r + 1 / r) :
    capLeft r b ^ 2 + capRight r b ^ 2 ≤ (17 : ℝ) / 18 := by
  have hrpos : 0 < r := by linarith
  have hbpos : 0 < b := by linarith
  apply two_caps_square_bound
    (capLeft r b) (capRight r b) (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (truncated_cap_le _
      (by simpa using ratio_sum_ge_two b 1 hbpos (by norm_num)))
      (le_of_lt cap_bound_lt_five_sixths)
  · exact le_trans (truncated_cap_le _ (ratio_sum_ge_two r b hrpos hbpos))
      (le_of_lt cap_bound_lt_five_sixths)
  · exact le_of_lt (sorted_cap_sum_lt r b hr hb hbr hinactive)

lemma sorted_outer_cross_negative (r b : ℝ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hbr : b ≤ r) : (b ^ 2 - r ^ 2 - 1) / (2 * r) < 0 := by
  have hrpos : 0 < r := by linarith
  have hsq : b ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbr) (show 0 ≤ r + b by linarith)]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Sort the three positive relation coefficients,
divide by the smallest, and identify the middle cap as the smallest cap.
The resulting scalar estimates are `sorted_cap_sum_lt`,
`sorted_caps_square_bound`, and `sorted_outer_cross_negative` above.

The finite cases at the end only identify the two outer indices. -/
theorem exceptional_cap_geometry (d : DeficitData)
    (h : ∃ i, triCap d.beta i ≤ 0) :
    (∑ i, d.cap i) < (4 : ℝ) / 3 ∧
    (∑ i, d.cap i ^ 2) ≤ (17 : ℝ) / 18 ∧
    (∀ i j, i ≠ j → 0 < d.cap i → 0 < d.cap j → ⟪d.v i, d.v j⟫ ≤ 0) := by
  classical
  let e : Equiv.Perm (Fin 3) := Tuple.sortDesc d.beta
  have hsort : Antitone (d.beta ∘ e) := Tuple.antitone_sortDesc d.beta
  let m := d.beta (e 2)
  let r := d.beta (e 0) / m
  let b := d.beta (e 1) / m
  have hm : 0 < m := d.beta_pos (e 2)
  have hm0 : m ≠ 0 := ne_of_gt hm
  have h01 : d.beta (e 1) ≤ d.beta (e 0) := hsort (by decide : (0 : Fin 3) ≤ 1)
  have h12 : d.beta (e 2) ≤ d.beta (e 1) := hsort (by decide : (1 : Fin 3) ≤ 2)
  have h02 : d.beta (e 2) ≤ d.beta (e 0) := h12.trans h01
  have hr : 1 ≤ r := (le_div_iff₀ hm).mpr (by simpa using h02)
  have hb : 1 ≤ b := (le_div_iff₀ hm).mpr (by simpa using h12)
  have hbr : b ≤ r := (div_le_div_iff_of_pos_right hm).mpr h01
  have hrpos : 0 < r := by linarith
  have hbpos : 0 < b := by linarith
  have hT0 : triCoefficient d.beta (e 0) = b + 1 / b := by
    rw [← DeficitSymmetry.coefficient_perm d.beta d.beta_pos e 0]
    change d.beta (e 1) / m + m / d.beta (e 1) = b + 1 / b
    dsimp [b]
    field_simp [hm0, ne_of_gt (d.beta_pos (e 1))]
  have hT1 : triCoefficient d.beta (e 1) = r + 1 / r := by
    rw [← DeficitSymmetry.coefficient_perm d.beta d.beta_pos e 1]
    change m / d.beta (e 0) + d.beta (e 0) / m = r + 1 / r
    dsimp [r]
    field_simp [hm0, ne_of_gt (d.beta_pos (e 0))]
    ring
  have hT2 : triCoefficient d.beta (e 2) = r / b + b / r := by
    rw [← DeficitSymmetry.coefficient_perm d.beta d.beta_pos e 2]
    change d.beta (e 0) / d.beta (e 1) + d.beta (e 1) / d.beta (e 0) = r / b + b / r
    dsimp [r, b]
    field_simp [hm0, ne_of_gt (d.beta_pos (e 0)), ne_of_gt (d.beta_pos (e 1))]
  have hTmax : ∀ k, triCoefficient d.beta (e k) ≤ r + 1 / r := by
    intro k
    fin_cases k
    · change triCoefficient d.beta (e 0) ≤ _
      rw [hT0]
      exact DeficitSymmetry.ratio_monotone r b hr hb hbr
    · change triCoefficient d.beta (e 1) ≤ _
      rw [hT1]
    · change triCoefficient d.beta (e 2) ≤ _
      rw [hT2]
      exact DeficitSymmetry.inner_ratio_le_outer r b hr hb hbr
  have hinactive : kappa ≤ r + 1 / r := by
    obtain ⟨i, hi⟩ := h
    have hmax := hTmax (e.symm i)
    simp only [e.apply_symm_apply] at hmax
    dsimp [triCap] at hi
    linarith
  have hcap0 : d.cap (e 0) = capLeft r b := by
    change max 0 (kappa - triCoefficient d.beta (e 0)) = capLeft r b
    rw [hT0]
    rfl
  have hcap1 : d.cap (e 1) = 0 := by
    change max 0 (kappa - triCoefficient d.beta (e 1)) = 0
    rw [hT1]
    exact max_eq_left (sub_nonpos.mpr hinactive)
  have hcap2 : d.cap (e 2) = capRight r b := by
    change max 0 (kappa - triCoefficient d.beta (e 2)) = capRight r b
    rw [hT2]
    rfl
  have hsum : (∑ i, d.cap i) = capLeft r b + capRight r b := by
    rw [← Equiv.sum_comp e d.cap]
    simp [Fin.sum_univ_succ, hcap0, hcap1, hcap2]
  have hsquares : (∑ i, d.cap i ^ 2) = capLeft r b ^ 2 + capRight r b ^ 2 := by
    rw [← Equiv.sum_comp e (fun i => d.cap i ^ 2)]
    simp [Fin.sum_univ_succ, hcap0, hcap1, hcap2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    exact sorted_cap_sum_lt r b hr hb hbr hinactive
  · rw [hsquares]
    exact sorted_caps_square_bound r b hr hb hbr hinactive
  · have hsumβ : (∑ i, d.beta i ^ 2) =
        d.beta (e 0) ^ 2 + d.beta (e 1) ^ 2 + d.beta (e 2) ^ 2 := by
      rw [← Equiv.sum_comp e (fun i => d.beta i ^ 2)]
      simp [Fin.sum_univ_succ, add_assoc]
    have hne02 : e 0 ≠ e 2 := e.injective.ne (by decide)
    have hinner : ⟪d.v (e 0), d.v (e 2)⟫ = (b ^ 2 - r ^ 2 - 1) / (2 * r) := by
      rw [d.inner_eq_triGram, triGram, ite_eq_right hne02, hsumβ]
      dsimp [r, b, m]
      field_simp [ne_of_gt (d.beta_pos (e 0)), ne_of_gt (d.beta_pos (e 2))]
      ring
    have houter : ⟪d.v (e 0), d.v (e 2)⟫ ≤ 0 := by
      rw [hinner]
      exact (sorted_outer_cross_negative r b hr hb hbr).le
    have hreverse : ⟪d.v (e 2), d.v (e 0)⟫ ≤ 0 := by
      simpa only [real_inner_comm] using houter
    intro i j hij hi hj
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨c, rfl⟩ := e.surjective j
    have hac : a ≠ c := fun heq => hij (congrArg e heq)
    fin_cases a <;> fin_cases c
    all_goals first
      | exact (hac rfl).elim
      | exact houter
      | exact hreverse
      | exact ((ne_of_gt hi : d.cap (e 1) ≠ 0) hcap1).elim
      | exact ((ne_of_gt hj : d.cap (e 1) ≠ 0) hcap1).elim

theorem horizontal_norm_sq_le_sum_sq (d : DeficitData)
    (hcross : ∀ i j, i ≠ j → 0 < d.cap i → 0 < d.cap j →
      ⟪d.v i, d.v j⟫ ≤ 0) :
    ‖d.horizontalVector‖ ^ 2 ≤ ∑ i, d.horizontal i ^ 2 := by
  have hterm (i j : Fin 3) :
      d.horizontal i * d.horizontal j * ⟪d.v i, d.v j⟫ ≤
        if i = j then d.horizontal i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [d.v_norm, pow_two]
    · simp only [ite_eq_right hij]
      by_cases hi : d.horizontal i = 0
      · simp [hi]
      by_cases hj : d.horizontal j = 0
      · simp [hj]
      have hi' : 0 < d.cap i :=
        lt_of_lt_of_le (lt_of_le_of_ne (d.horizontal_nonneg i) (Ne.symm hi))
          (d.horizontal_le_cap i)
      have hj' : 0 < d.cap j :=
        lt_of_lt_of_le (lt_of_le_of_ne (d.horizontal_nonneg j) (Ne.symm hj))
          (d.horizontal_le_cap j)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (d.horizontal_nonneg i) (d.horizontal_nonneg j))
        (hcross i j hij hi' hj')
  calc
    ‖d.horizontalVector‖ ^ 2 =
        ∑ i, ∑ j, d.horizontal i * d.horizontal j * ⟪d.v i, d.v j⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [DeficitData.horizontalVector, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (d.v i) (d.v j)]
    _ ≤ ∑ i, ∑ j, if i = j then d.horizontal i ^ 2 else 0 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp

theorem exceptional_norm_sq_bound (d : DeficitData)
    (h : ∃ i, triCap d.beta i ≤ 0) : ‖d.repair‖ ^ 2 ≤ (17 : ℝ) / 18 := by
  obtain ⟨hA, hsquares, hcross⟩ := exceptional_cap_geometry d h
  have hlam : d.capSum / Real.sqrt 2 ≤ 1 := by
    apply (div_le_iff₀ sqrt_two_pos).2
    dsimp [DeficitData.capSum]
    linarith [sqrt_two_gt_seven_fifths]
  have hterm (i : Fin 3) :
      d.horizontal i ^ 2 + (d.capSum / Real.sqrt 2) *
        d.horizontal i * (d.cap i - d.horizontal i) ≤ d.cap i ^ 2 := by
    have hp := mul_le_mul_of_nonneg_right hlam (d.variance_nonneg i)
    have hcap := mul_nonneg (d.cap_nonneg i)
      (sub_nonneg.mpr (d.horizontal_le_cap i))
    nlinarith only [hp, hcap]
  calc
    ‖d.repair‖ ^ 2 ≤ d.liftedValue := d.norm_sq_le_liftedValue
    _ ≤ (∑ i, d.horizontal i ^ 2) + (d.capSum / Real.sqrt 2) *
        ∑ i, d.horizontal i * (d.cap i - d.horizontal i) := by
      unfold DeficitData.liftedValue
      gcongr
      exact horizontal_norm_sq_le_sum_sq d hcross
    _ = ∑ i, (d.horizontal i ^ 2 + (d.capSum / Real.sqrt 2) *
        d.horizontal i * (d.cap i - d.horizontal i)) := by
      rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, d.cap i ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ _ := hsquares

theorem exceptional_norm_lt_one (d : DeficitData)
    (h : ∃ i, triCap d.beta i ≤ 0) : ‖d.repair‖ < 1 := by
  have hsq := exceptional_norm_sq_bound d h
  nlinarith [norm_nonneg d.repair]

end DeficitExceptional
end ShieldsKazarinoff
