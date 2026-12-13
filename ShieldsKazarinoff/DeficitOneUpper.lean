import ShieldsKazarinoff.DeficitInterior
import ShieldsKazarinoff.DeficitExceptional

/-!
# One-upper maxima: scalar parameter estimates

The three height bounds are obtained directly from AM--GM after splitting
the sign of the coefficient of b. This avoids differentiating the envelope
or estimating square roots of variable parameters. Uncompiled draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.DeficitOneUpper

def A (b : ℝ) : ℝ := kappa - b - 1 / b
def D (r b : ℝ) : ℝ := kappa * (b + 1 - r) - 2 * b / r
def S (r b : ℝ) : ℝ := b + 1 / b + (1 + 1 / b) * r + (b + 1) / r
def Z (r b : ℝ) : ℝ := 5 - S r b / Real.sqrt 2

lemma s_lower (r b q l : ℝ) (hr : 0 < r) (hb : 0 < b)
    (hq : q ≤ b + 1 / b) (hl : 0 ≤ l) (hl2 : l ^ 2 < 4 * (q + 2)) :
    q + l < S r b := by
  let p := (1 + 1 / b) * r
  let v := (b + 1) / r
  have hp : 0 < p := by dsimp [p]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hid : p * v = b + 2 + 1 / b := by
    dsimp [p, v]
    field_simp [ne_of_gt hr, ne_of_gt hb]
    ring
  have hsq : 4 * (q + 2) ≤ (p + v) ^ 2 := by
    nlinarith [sq_nonneg (p - v)]
  have hsum : l < p + v := by
    by_contra hbad
    have hprod := mul_nonneg (show 0 ≤ l - (p + v) by linarith)
      (show 0 ≤ l + (p + v) by linarith)
    nlinarith
  dsimp [S]
  dsimp [p, v] at hsum
  linarith

lemma z_lt_of_lower (r b z₀ : ℝ)
    (hS : (5 - z₀) * Real.sqrt 2 < S r b) : Z r b < z₀ := by
  have h := (lt_div_iff₀ sqrt_two_pos).mpr hS
  dsimp [Z]
  linarith

lemma z_first (r b : ℝ) (hr : 0 < r) (hb : 1 ≤ b) : Z r b < (19 : ℝ) / 25 := by
  have hbp : 0 < b := by linarith
  have h1 := DeficitExceptional.ratio_sum_ge_two b 1 hbp (by norm_num)
  have h2 := DeficitExceptional.ratio_sum_ge_two r 1 hr (by norm_num)
  have h3 := DeficitExceptional.ratio_sum_ge_two r b hr hbp
  have hid : S r b = (b + 1 / b) + (r + 1 / r) + (r / b + b / r) := by
    dsimp [S]
    field_simp [ne_of_gt hr, ne_of_gt hbp]
    ring
  have hs : 6 ≤ S r b := by
    simp only [div_one] at h1 h2
    linarith
  apply z_lt_of_lower
  linarith [sqrt_two_lt_99_70]

lemma z_second (r b : ℝ) (hr : 0 < r) (hb : (3 : ℝ) / 2 ≤ b) :
    Z r b < (3 : ℝ) / 5 := by
  have hb1 : 1 ≤ b := by linarith
  have hq : (13 : ℝ) / 6 ≤ b + 1 / b := by
    have h := DeficitSymmetry.ratio_monotone b (3 / 2) hb1 (by norm_num) hb
    norm_num at h
    exact h
  have hs := s_lower r b (13 / 6) (102 / 25) hr (by linarith) hq
    (by norm_num) (by norm_num)
  apply z_lt_of_lower
  linarith [sqrt_two_lt_99_70]

lemma z_third (r b : ℝ) (hr : 0 < r) (hb : 2 ≤ b) : Z r b < (1 : ℝ) / 4 := by
  have hb1 : 1 ≤ b := by linarith
  have hq : (5 : ℝ) / 2 ≤ b + 1 / b := by
    have h := DeficitSymmetry.ratio_monotone b 2 hb1 (by norm_num) hb
    norm_num at h
    exact h
  have hs := s_lower r b (5 / 2) (106 / 25) hr (by linarith) hq
    (by norm_num) (by norm_num)
  apply z_lt_of_lower
  linarith [sqrt_two_lt_99_70]

lemma a_first (b : ℝ) (hb : 1 ≤ b) (ha : 0 ≤ A b) : A b ^ 2 < (7 : ℝ) / 10 := by
  have ht := DeficitExceptional.ratio_sum_ge_two b 1 (by linarith) (by norm_num)
  simp only [div_one] at ht
  have hcap : A b ≤ kappa - 2 := by dsimp [A]; linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hcap)
    (show 0 ≤ (kappa - 2) + A b by linarith [kappa_gt_two])
  dsimp [kappa] at hmul
  nlinarith [sqrt_two_sq, sqrt_two_gt_140_99]

lemma a_second (b : ℝ) (hb : (3 : ℝ) / 2 ≤ b) (ha : 0 ≤ A b) :
    A b ^ 2 < (4 : ℝ) / 9 := by
  have ht := DeficitSymmetry.ratio_monotone b (3 / 2) (by linarith) (by norm_num) hb
  norm_num at ht
  have hcap : A b < (2 : ℝ) / 3 := by
    dsimp [A, kappa]
    linarith [sqrt_two_lt_99_70]
  nlinarith [mul_pos (sub_pos.mpr hcap) (show 0 < 2 / 3 + A b by linarith)]

lemma a_third (b : ℝ) (hb : 2 ≤ b) (ha : 0 ≤ A b) : A b ^ 2 < (1 : ℝ) / 9 := by
  have ht := DeficitSymmetry.ratio_monotone b 2 (by linarith) (by norm_num) hb
  norm_num at ht
  have hcap : A b < (1 : ℝ) / 3 := by
    dsimp [A, kappa]
    linarith [sqrt_two_lt_99_70]
  nlinarith [mul_pos (sub_pos.mpr hcap) (show 0 < 1 / 3 + A b by linarith)]

/-- Uniform upper bound for the weighted remaining capacity. -/
lemma d_bound (r b B H : ℝ) (hr : 0 < r) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hbB : b ≤ B) (hH : kappa - 2 < H)
    (hgap : (kappa * (B + 1) - H) ^ 2 < 8 * kappa * B) : D r b < H := by
  have hk : 0 < kappa := kappa_pos
  have hBp : 0 < B := by linarith
  by_cases hcoef : 0 ≤ kappa - 2 / r
  · have hDb : D r b ≤ D r B := by
      have hp := mul_nonneg (sub_nonneg.mpr hbB) hcoef
      have hid : D r B - D r b = (B - b) * (kappa - 2 / r) := by dsimp [D]; ring
      linarith
    let L := kappa * r + 2 * B / r
    have hL : 0 < L := by dsimp [L]; positivity
    have hid : L ^ 2 - (kappa * r - 2 * B / r) ^ 2 = 8 * kappa * B := by
      dsimp [L]
      field_simp [ne_of_gt hr]
      ring
    have hLsq : 8 * kappa * B ≤ L ^ 2 := by nlinarith [sq_nonneg (kappa * r - 2 * B / r)]
    have hlarge : kappa * (B + 1) - H < L := by
      by_contra hbad
      have hp := mul_nonneg (show 0 ≤ kappa * (B + 1) - H - L by linarith)
        (show 0 ≤ kappa * (B + 1) - H + L by linarith)
      nlinarith
    have hDB : D r B < H := by dsimp [D, L] at *; nlinarith
    exact hDb.trans_lt hDB
  · have hcoef' : kappa - 2 / r < 0 := lt_of_not_ge hcoef
    have hkr : kappa * r < 2 := by
      have hmul := mul_neg_of_neg_of_pos hcoef' hr
      have hid : (kappa - 2 / r) * r = kappa * r - 2 := by
        field_simp [ne_of_gt hr]
        ring
      linarith
    have hr1 : r < 1 := by
      have hp := mul_pos (sub_pos.mpr kappa_gt_two) hr
      nlinarith
    have hDb : D r b ≤ D r 1 := by
      have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) hcoef'.le
      have hid : D r b - D r 1 = (b - 1) * (kappa - 2 / r) := by dsimp [D]; ring
      linarith
    have hD1 : D r 1 ≤ kappa - 2 := by
      have hp := mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ 2 - kappa * r by linarith)
      have hid : (kappa - 2) - D r 1 = (1 - r) * (2 - kappa * r) / r := by
        dsimp [D]
        field_simp [ne_of_gt hr]
        ring
      have hdiv := div_nonneg hp hr.le
      linarith
    exact (hDb.trans hD1).trans_lt hH

lemma d_first (r b : ℝ) (hr : 0 < r) (hb : 1 ≤ b) (hb' : b ≤ (3 : ℝ) / 2) :
    D r b < (5 : ℝ) / 4 := by
  apply d_bound r b (3 / 2) (5 / 4) hr hb (by norm_num) hb'
  · linarith [deficit_kappa_lt_three]
  · dsimp [kappa]
    nlinarith [sqrt_two_sq, sqrt_two_gt_140_99]

lemma d_second (r b : ℝ) (hr : 0 < r) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    D r b < (9 : ℝ) / 5 := by
  apply d_bound r b 2 (9 / 5) hr hb (by norm_num) hb'
  · linarith [deficit_kappa_lt_three]
  · dsimp [kappa]
    nlinarith [sqrt_two_sq, sqrt_two_gt_140_99]

lemma d_third (r b : ℝ) (hr : 0 < r) (hb : 1 ≤ b) (hb' : b ≤ 1 + Real.sqrt 2) :
    D r b < (5 : ℝ) / 2 := by
  apply d_bound r b (1 + Real.sqrt 2) (5 / 2) hr hb (by positivity) hb'
  · linarith [deficit_kappa_lt_three]
  · have hid : 8 * kappa * (1 + Real.sqrt 2) -
        (kappa * ((1 + Real.sqrt 2) + 1) - 5 / 2) ^ 2 =
        4 * Real.sqrt 2 - 9 / 4 := by
      have hKB : kappa * ((1 + Real.sqrt 2) + 1) = 4 + 4 * Real.sqrt 2 := by
        dsimp [kappa]
        nlinarith [sqrt_two_sq]
      rw [hKB]
      dsimp [kappa]
      nlinarith [sqrt_two_sq]
    have hp : 0 < 4 * Real.sqrt 2 - 9 / 4 := by linarith [sqrt_two_gt_seven_fifths]
    linarith

theorem normalized_value_lt_one (r b F : ℝ) (hr : 0 < r) (hb : 1 ≤ b)
    (ha : 0 < A b) (hz : 0 ≤ Z r b) (hD : 0 ≤ D r b)
    (hF : F ≤ A b ^ 2 + Z r b * D r b ^ 2 / 4) : F < 1 := by
  have hbtop : b < 1 + Real.sqrt 2 := by
    have h := (DeficitInterior.ratio_cap_interval b (by linarith) ha).2
    linarith
  by_cases hfirst : b ≤ (3 : ℝ) / 2
  · have h := DeficitCritical.one_upper_first_range (A b) (Z r b) (D r b)
      (a_first b hb ha.le) hz (z_first r b hr hb) hD (d_first r b hr hb hfirst)
    linarith [oneUpperConstant₁_lt_one]
  · have hbmid : (3 : ℝ) / 2 ≤ b := le_of_not_ge hfirst
    by_cases hsecond : b ≤ 2
    · have h := DeficitCritical.one_upper_second_range (A b) (Z r b) (D r b)
        (a_second b hbmid ha.le) hz (z_second r b hr hbmid) hD (d_second r b hr hb hsecond)
      linarith [oneUpperConstant₂_lt_one]
    · have hb2 : 2 ≤ b := le_of_not_ge hsecond
      have h := DeficitCritical.one_upper_third_range (A b) (Z r b) (D r b)
        (a_third b hb2 ha.le) hz (z_third r b hr hb2) hD (d_third r b hr hb hbtop.le)
      linarith [oneUpperConstant₃_lt_one]

lemma weighted_gradient (d : DeficitData) (x : Triple) :
    (∑ i, d.beta i * boxGradient d.beta x i) = boxLambda d.beta *
      ((∑ i, d.beta i * triCap d.beta i) - 2 * ∑ i, d.beta i * x i) := by
  have hbalance : (∑ i, d.beta i * ⟪d.v i, ∑ j, x j • d.v j⟫_ℝ) = 0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, d.balance, inner_zero_left]
  calc
    _ = 2 * (∑ i, d.beta i * ⟪d.v i, ∑ j, x j • d.v j⟫_ℝ) +
        boxLambda d.beta * ((∑ i, d.beta i * triCap d.beta i) -
          2 * ∑ i, d.beta i * x i) := by
      simp only [DeficitInterior.gradient_eq_inner, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      ring
    _ = _ := by rw [hbalance]; ring

lemma ordered_maximum_lt_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x)
    (hmax : ∀ y, InDeficitBox d.beta y → boxValue d.beta y ≤ boxValue d.beta x)
    (hλ : 1 < boxLambda d.beta) (hxpos : ∀ i, 0 < x i)
    (hi : x 0 = triCap d.beta 0)
    (hf1 : x 1 < triCap d.beta 1) (hf2 : x 2 < triCap d.beta 2)
    (hsort : d.beta 2 ≤ d.beta 1) : boxValue d.beta x < 1 := by
  let m := d.beta 2
  let r := d.beta 0 / m
  let b := d.beta 1 / m
  let z := boxLambda d.beta - 1
  let c := triGram d.beta 1 2
  have hm : 0 < m := d.beta_pos 2
  have hr : 0 < r := div_pos (d.beta_pos 0) hm
  have hb : 1 ≤ b := (le_div_iff₀ hm).mpr (by simpa using hsort)
  have hz : 0 < z := sub_pos.mpr hλ
  have hn0 := ne_of_gt (d.beta_pos 0)
  have hn1 := ne_of_gt (d.beta_pos 1)
  have hn2 := ne_of_gt (d.beta_pos 2)
  have hA : triCap d.beta 0 = A b := by
    dsimp [A, b, m, triCap, triCoefficient]
    norm_num
    field_simp [hn1, hn2]
    ring
  have hZ : z = Z r b := by
    dsimp [z, Z, S, boxLambda, r, b, m, triCap, triCoefficient, kappa]
    norm_num [Fin.sum_univ_succ]
    field_simp [hn0, hn1, hn2, ne_of_gt sqrt_two_pos]
    ring_nf
    simp only [sqrt_two_sq]
    ring
  have hD : (d.beta 1 * triCap d.beta 1 + d.beta 2 * triCap d.beta 2 -
      d.beta 0 * triCap d.beta 0) / m = D r b := by
    dsimp [D, r, b, m, triCap, triCoefficient]
    norm_num
    field_simp [hn0, hn1, hn2]
    ring
  have hg0 := boxGradient_nonneg_of_pos d.beta x hx hmax 0 (hxpos 0)
  have hg1 := boxGradient_eq_zero_of_free d.beta x hx hmax 1 (hxpos 1) hf1
  have hg2 := boxGradient_eq_zero_of_free d.beta x hx hmax 2 (hxpos 2) hf2
  have hwgrad : 0 ≤ ∑ i, d.beta i * boxGradient d.beta x i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hg1, hg2, mul_zero, add_zero]
    exact mul_nonneg (d.beta_pos 0).le hg0
  rw [weighted_gradient] at hwgrad
  have hcapacity : 0 ≤ (∑ i, d.beta i * triCap d.beta i) -
      2 * ∑ i, d.beta i * x i := by
    by_contra hbad
    have hneg := mul_neg_of_pos_of_neg (show 0 < boxLambda d.beta by linarith)
      (lt_of_not_ge hbad)
    linarith
  have hraw : d.beta 1 * x 1 + d.beta 2 * x 2 ≤
      (d.beta 1 * triCap d.beta 1 + d.beta 2 * triCap d.beta 2 -
        d.beta 0 * triCap d.beta 0) / 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hi] at hcapacity
    linarith
  have hweight : b * x 1 + x 2 ≤ D r b / 2 := by
    have hβ1 : d.beta 1 = b * m := by dsimp [b]; field_simp [ne_of_gt hm]
    have hDmul := (div_eq_iff (ne_of_gt hm)).mp hD
    rw [hDmul, hβ1] at hraw
    have hscaled : m * (b * x 1 + x 2) ≤ m * (D r b / 2) := by
      change b * m * x 1 + m * x 2 ≤ D r b * m / 2 at hraw
      nlinarith only [hraw]
    exact (mul_le_mul_left hm).mp hscaled
  have hDnonneg : 0 ≤ D r b := by
    have hp : 0 ≤ b * x 1 := mul_nonneg (by linarith) (hx 1).1
    linarith [(hx 2).1]
  have hdiag (j : Fin 3) : triGram d.beta j j = 1 := by simp [triGram]
  have h10 := DeficitInterior.gram_symm d.beta 1 0
  have h20 := DeficitInterior.gram_symm d.beta 2 0
  have h21 := DeficitInterior.gram_symm d.beta 2 1
  let t := min (triCap d.beta 1 - x 1) (x 2) / 2
  let v : Triple := ![0, 1, -1]
  have ht : 0 < t := div_pos (lt_min (sub_pos.mpr hf1) (hxpos 2)) (by norm_num)
  have ht1 : t ≤ triCap d.beta 1 - x 1 := by
    have hm := min_le_left (triCap d.beta 1 - x 1) (x 2)
    dsimp [t]
    linarith
  have ht2 : t ≤ x 2 := by
    have hm := min_le_right (triCap d.beta 1 - x 1) (x 2)
    dsimp [t]
    linarith [hxpos 2]
  have hdir : (∑ j, boxGradient d.beta x j * v j) = 0 := by
    simp [v, Fin.sum_univ_succ, hg1, hg2]
  have hfeasible : InDeficitBox d.beta (fun j => x j + t * v j) := by
    intro j
    fin_cases j
    · simpa [v] using hx 0
    · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
      constructor <;> linarith [(hx 1).1]
    · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_neg_one]
      constructor <;> linarith [(hx 2).2]
  have hh := boxHomogeneous_nonpos_of_feasible_direction d.beta x v hmax hdir t
    (ne_of_gt ht) hfeasible
  have hhEq : boxHomogeneous d.beta v = -2 * z - 2 * c := by
    dsimp [boxHomogeneous, v, z, c]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      hdiag, h21]
    ring
  have hcz : -z ≤ c := by rw [hhEq] at hh; linarith
  have hvalue : boxValue d.beta x = triCap d.beta 0 ^ 2 +
      z * ((x 1) ^ 2 + (x 2) ^ 2) - 2 * c * x 1 * x 2 := by
    have hid : boxValue d.beta x - (triCap d.beta 0 ^ 2 +
        z * ((x 1) ^ 2 + (x 2) ^ 2) - 2 * c * x 1 * x 2) =
        x 1 * boxGradient d.beta x 1 + x 2 * boxGradient d.beta x 2 := by
      dsimp [boxValue, boxGradient, z, c]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hi, hdiag, h10, h20, h21]
      ring
    rw [hg1, hg2, mul_zero, mul_zero, add_zero] at hid
    linarith
  have hquad := DeficitCritical.two_free_quadratic_le z c b (x 1) (x 2) (D r b)
    hz.le hcz hb (hx 1).1 (hx 2).1 hweight
  have hF : boxValue d.beta x ≤ A b ^ 2 + Z r b * D r b ^ 2 / 4 := by
    rw [hvalue, ← hA, ← hZ]
    linarith
  exact normalized_value_lt_one r b _ hr hb (by rw [← hA]; exact ha 0)
    (by rw [← hZ]; exact hz.le) hDnonneg hF

theorem one_upper_lt_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x)
    (hmax : ∀ y, InDeficitBox d.beta y → boxValue d.beta y ≤ boxValue d.beta x)
    (hλ : 1 < boxLambda d.beta) (hxpos : ∀ i, 0 < x i)
    (i : Fin 3) (hi : x i = triCap d.beta i)
    (hfree : ∀ j, j ≠ i → x j < triCap d.beta j) : boxValue d.beta x < 1 := by
  classical
  obtain ⟨e, he0, hsort⟩ := DeficitSymmetry.exists_perm_first_sorted d.beta i
  let d' := d.reindex e
  let x' := x ∘ e
  have ha' : ∀ j, 0 < triCap d'.beta j := by
    intro j
    change 0 < triCap (d.beta ∘ e) j
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos]
    exact ha _
  have hx' : InDeficitBox d'.beta x' :=
    (DeficitSymmetry.box_perm d.beta x d.beta_pos e).mpr hx
  have hmax' : ∀ y, InDeficitBox d'.beta y → boxValue d'.beta y ≤ boxValue d'.beta x' := by
    intro y hy
    let y' := y ∘ e.symm
    have hy' : InDeficitBox d.beta y' := by
      intro j
      have h := hy (e.symm j)
      change 0 ≤ y (e.symm j) ∧ y (e.symm j) ≤ triCap (d.beta ∘ e) (e.symm j) at h
      simpa [y', DeficitSymmetry.cap_perm d.beta d.beta_pos e] using h
    have hm := hmax y' hy'
    have hey : y' ∘ e = y := by funext j; simp [y', Function.comp_def]
    change boxValue (d.beta ∘ e) y ≤ boxValue (d.beta ∘ e) (x ∘ e)
    rw [← hey, DeficitSymmetry.value_perm d.beta y' d.beta_pos,
      DeficitSymmetry.value_perm d.beta x d.beta_pos]
    exact hm
  have hλ' : 1 < boxLambda d'.beta := by
    change 1 < boxLambda (d.beta ∘ e)
    rw [DeficitSymmetry.lambda_perm d.beta d.beta_pos]
    exact hλ
  have hpos' : ∀ j, 0 < x' j := fun j => hxpos (e j)
  have hi' : x' 0 = triCap d'.beta 0 := by
    change x (e 0) = triCap (d.beta ∘ e) 0
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos, he0]
    exact hi
  have hfree' : ∀ j, j ≠ (0 : Fin 3) → x' j < triCap d'.beta j := by
    intro j hj
    change x (e j) < triCap (d.beta ∘ e) j
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos]
    apply hfree
    intro heq
    have := e.injective (heq.trans he0.symm)
    exact hj this
  have h := ordered_maximum_lt_one d' ha' x' hx' hmax' hλ' hpos' hi'
    (hfree' 1 (by decide)) (hfree' 2 (by decide)) hsort
  change boxValue (d.beta ∘ e) (x ∘ e) < 1 at h
  rwa [DeficitSymmetry.value_perm d.beta x d.beta_pos] at h

end ShieldsKazarinoff.DeficitOneUpper
