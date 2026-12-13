module

public import ShieldsKazarinoff.DeficitScalar

/-!
# Analytic critical-point estimates

The lemmas in this file are scalar forms of the interior, one-upper, and
two-upper estimates.  Their inputs are the identities and inequalities
obtained by normalization and the box first- and second-order conditions.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff
namespace DeficitCritical

def interiorCap (t u : ℝ) : ℝ := kappa + 2 - u ^ 2 / t ^ 2
def interiorSum (t u : ℝ) : ℝ := 3 * kappa + 2 - u - (u ^ 2 + u) / t ^ 2
def interiorWeightedSum (t u : ℝ) : ℝ :=
  kappa * (1 + u) + 4 - 2 * t ^ 2 - 2 * u ^ 2 / t ^ 2

lemma interior_cap_comparison (t u : ℝ) (ht : 0 < t) (hu : 2 * t ≤ u) :
    interiorCap t u ≤ kappa - 2 := by
  have hut : 0 ≤ u + 2 * t := by linarith
  have hsq : 4 * t ^ 2 ≤ u ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hut]
  have hdiv : 4 ≤ u ^ 2 / t ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    nlinarith only [hsq]
  dsimp [interiorCap]
  linarith

lemma interior_sum_comparison (t u : ℝ) (ht : 0 < t) (hu : 2 * t ≤ u) :
    interiorSum t u ≤ (kappa - 2) + 2 * (kappa - t - 1 / t) := by
  have hnum : 0 ≤ u ^ 2 + u - (4 * t ^ 2 + 2 * t) := by
    have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u + 2 * t by linarith)
    nlinarith only [h, hu]
  have hid : ((kappa - 2) + 2 * (kappa - t - 1 / t)) -
      interiorSum t u = (u - 2 * t) +
        (u ^ 2 + u - (4 * t ^ 2 + 2 * t)) / t ^ 2 := by
    dsimp [interiorSum]
    field_simp [ne_of_gt ht]
    <;> ring
  have hright : 0 ≤ (u - 2 * t) +
      (u ^ 2 + u - (4 * t ^ 2 + 2 * t)) / t ^ 2 :=
    add_nonneg (sub_nonneg.mpr hu) (div_nonneg hnum (sq_nonneg t))
  linarith only [hid, hright]

lemma interior_weighted_comparison (t u : ℝ) (ht : 0 < t)
    (ht' : t ≤ 2 * Real.sqrt 2) (hu : 2 * t ≤ u) :
    interiorWeightedSum t u ≤
      (kappa - 2) + 2 * t * (kappa - t - 1 / t) := by
  have hkt : kappa * t ≤ 8 := by
    have h := mul_nonneg (le_of_lt kappa_pos) (sub_nonneg.mpr ht')
    dsimp [kappa] at h ⊢
    nlinarith [sqrt_two_sq]
  have hfactor : 0 ≤ 2 * (u + 2 * t) - kappa * t ^ 2 := by
    have h := mul_nonneg (le_of_lt ht) (show 0 ≤ 8 - kappa * t by linarith)
    nlinarith only [hu, h]
  have hid : ((kappa - 2) + 2 * t * (kappa - t - 1 / t)) -
      interiorWeightedSum t u =
      (u - 2 * t) * (2 * (u + 2 * t) - kappa * t ^ 2) / t ^ 2 := by
    dsimp [interiorWeightedSum]
    field_simp [ne_of_gt ht]
    <;> ring
  have hright : 0 ≤
      (u - 2 * t) * (2 * (u + 2 * t) - kappa * t ^ 2) / t ^ 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hfactor) (sq_nonneg t)
  linarith only [hid, hright]

/-- Symmetrization for the interior critical-point bound, with `t=sqrt(pq)`
and `u=p+q`.  All three factors decrease when `u` is replaced by `2t`. -/
theorem interior_normalized_bound (t u : ℝ) (ht : 0 < t)
    (ht' : t ≤ 2 * Real.sqrt 2) (hu : 2 * t ≤ u)
    (ha : 0 < interiorCap t u) (hA : 0 < interiorSum t u)
    (hB : 0 < interiorWeightedSum t u) (hd : 0 < kappa - t - 1 / t) :
    interiorSum t u * interiorCap t u * interiorWeightedSum t u /
      (4 * Real.sqrt 2) ≤ interiorConstant := by
  have h₁ := interior_cap_comparison t u ht hu
  have h₂ := interior_sum_comparison t u ht hu
  have h₃ := interior_weighted_comparison t u ht ht' hu
  have ha₀ : 0 < kappa - 2 := by linarith [kappa_gt_two]
  have hA₀ : 0 < (kappa - 2) + 2 * (kappa - t - 1 / t) := by positivity
  have hB₀ : 0 < (kappa - 2) + 2 * t * (kappa - t - 1 / t) := by positivity
  have hp : interiorSum t u * interiorCap t u * interiorWeightedSum t u ≤
      ((kappa - 2) + 2 * (kappa - t - 1 / t)) * (kappa - 2) *
        ((kappa - 2) + 2 * t * (kappa - t - 1 / t)) := by
    gcongr
  calc
    _ ≤ (((kappa - 2) + 2 * (kappa - t - 1 / t)) * (kappa - 2) *
        ((kappa - 2) + 2 * t * (kappa - t - 1 / t))) /
        (4 * Real.sqrt 2) := div_le_div_of_nonneg_right hp (by positivity)
    _ = (kappa - 2) / (4 * Real.sqrt 2) *
        ((kappa - 2) + 2 * (kappa - t - 1 / t)) *
        ((kappa - 2) + 2 * t * (kappa - t - 1 / t)) := by ring
    _ ≤ interiorConstant := interior_symmetric_bound t ht hd

/-! ## One upper coordinate -/

/-- Positive semidefiniteness on the two free coordinates implies
`c ≥ -z`; that single inequality is enough for the triangle comparison. -/
lemma two_free_quadratic_le (z c b x y D : ℝ)
    (hz : 0 ≤ z) (hc : -z ≤ c) (hb : 1 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : b * x + y ≤ D / 2) :
    z * (x ^ 2 + y ^ 2) - 2 * c * x * y ≤ z * D ^ 2 / 4 := by
  have hxy : x + y ≤ D / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hx]
  have hDpos : 0 ≤ D := by linarith
  have hsum : (x + y) ^ 2 ≤ (D / 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ D / 2 + (x + y) by linarith)]
  have hcross := mul_nonneg (show 0 ≤ z + c by linarith) (mul_nonneg hx hy)
  have hzmul := mul_le_mul_of_nonneg_left hsum hz
  nlinarith only [hcross, hzmul]

lemma one_upper_first_range (a z D : ℝ)
    (ha : a ^ 2 < (7 : ℝ) / 10)
    (hz : 0 ≤ z) (hz' : z < (19 : ℝ) / 25)
    (hD : 0 ≤ D) (hD' : D < (5 : ℝ) / 4) :
    a ^ 2 + z * D ^ 2 / 4 < (319 : ℝ) / 320 := by
  have hs : D ^ 2 < ((5 : ℝ) / 4) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hD') (show 0 < 5 / 4 + D by linarith)]
  have hp := mul_le_mul_of_nonneg_left (le_of_lt hs) hz
  nlinarith only [ha, hp, hz']

lemma one_upper_second_range (a z D : ℝ)
    (ha : a ^ 2 < (4 : ℝ) / 9)
    (hz : 0 ≤ z) (hz' : z < (3 : ℝ) / 5)
    (hD : 0 ≤ D) (hD' : D < (9 : ℝ) / 5) :
    a ^ 2 + z * D ^ 2 / 4 < (4187 : ℝ) / 4500 := by
  have hs : D ^ 2 < ((9 : ℝ) / 5) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hD') (show 0 < 9 / 5 + D by linarith)]
  have hp := mul_le_mul_of_nonneg_left (le_of_lt hs) hz
  nlinarith only [ha, hp, hz']

lemma one_upper_third_range (a z D : ℝ)
    (ha : a ^ 2 < (1 : ℝ) / 9)
    (hz : 0 ≤ z) (hz' : z < (1 : ℝ) / 4)
    (hD : 0 ≤ D) (hD' : D < (5 : ℝ) / 2) :
    a ^ 2 + z * D ^ 2 / 4 < (289 : ℝ) / 576 := by
  have hs : D ^ 2 < ((5 : ℝ) / 2) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hD') (show 0 < 5 / 2 + D by linarith)]
  have hp := mul_le_mul_of_nonneg_left (le_of_lt hs) hz
  nlinarith only [ha, hp, hz']

/-! ## Two upper coordinates -/

def twoUpperHeight (t : ℝ) : ℝ := Real.sqrt 2 - 2 * Real.sqrt 2 / t + 1 / t ^ 2
def pairEnvelope (t : ℝ) : ℝ := (1 - (t - Real.sqrt 2) ^ 2) ^ 2

lemma height_mono (t u : ℝ) (ht : (3 : ℝ) / 2 ≤ t) (htu : t ≤ u) :
    twoUpperHeight t ≤ twoUpperHeight u := by
  have htpos : 0 < t := by linarith
  have hup : 0 < u := by linarith
  have hst : 0 ≤ Real.sqrt 2 * t - 1 := by
    have hp := mul_nonneg (show 0 ≤ Real.sqrt 2 - 7 / 5 by
      linarith [sqrt_two_gt_seven_fifths]) (sub_nonneg.mpr ht)
    nlinarith [sqrt_two_gt_seven_fifths]
  have hsu : 0 ≤ Real.sqrt 2 * u - 1 := by
    have hp := mul_nonneg (show 0 ≤ Real.sqrt 2 - 7 / 5 by
      linarith [sqrt_two_gt_seven_fifths]) (show 0 ≤ u - 3 / 2 by linarith)
    nlinarith [sqrt_two_gt_seven_fifths]
  have hfactor : 0 ≤ 2 * Real.sqrt 2 * t * u - t - u := by
    nlinarith [mul_nonneg hst (le_of_lt hup), mul_nonneg hsu (le_of_lt htpos)]
  have hid : twoUpperHeight u - twoUpperHeight t =
      (u - t) * (2 * Real.sqrt 2 * t * u - t - u) / (t ^ 2 * u ^ 2) := by
    dsimp [twoUpperHeight]
    field_simp [ne_of_gt htpos, ne_of_gt hup]
    <;> ring
  have hright : 0 ≤
      (u - t) * (2 * Real.sqrt 2 * t * u - t - u) / (t ^ 2 * u ^ 2) := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr htu) hfactor)
      (mul_nonneg (sq_nonneg t) (sq_nonneg u))
  linarith only [hid, hright]

lemma pairEnvelope_antitone (t u : ℝ) (ht : Real.sqrt 2 ≤ t)
    (htu : t ≤ u) (hu : u ≤ Real.sqrt 2 + 1) :
    pairEnvelope u ≤ pairEnvelope t := by
  have h₁ : 0 ≤ u - Real.sqrt 2 := by linarith
  have h₂ : 0 ≤ t - Real.sqrt 2 := by linarith
  have h₃ : (t - Real.sqrt 2) ^ 2 ≤ (u - Real.sqrt 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htu)
      (show 0 ≤ u + t - 2 * Real.sqrt 2 by linarith)]
  have h₄ : 0 ≤ 1 - (u - Real.sqrt 2) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - (u - Real.sqrt 2) by linarith)
      (show 0 ≤ 1 + (u - Real.sqrt 2) by linarith)]
  have h₅ : 0 ≤ 1 - (t - Real.sqrt 2) ^ 2 := by linarith
  dsimp [pairEnvelope]
  nlinarith [mul_nonneg
    (show 0 ≤ (1 - (t - Real.sqrt 2) ^ 2) - (1 - (u - Real.sqrt 2) ^ 2) by linarith)
    (add_nonneg h₄ h₅)]

lemma first_envelope_cap : pairEnvelope ((3 : ℝ) / 2) ≤ ((139 : ℝ) / 140) ^ 2 := by
  have hi : 1 - ((3 : ℝ) / 2 - Real.sqrt 2) ^ 2 =
      3 * Real.sqrt 2 - 13 / 4 := by nlinarith [sqrt_two_sq]
  have hlo : 0 ≤ 3 * Real.sqrt 2 - 13 / 4 := by
    linarith [sqrt_two_gt_seven_fifths]
  have hhi : 3 * Real.sqrt 2 - 13 / 4 ≤ (139 : ℝ) / 140 := by
    linarith [sqrt_two_lt_99_70]
  dsimp [pairEnvelope]
  rw [hi]
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi)
    (show 0 ≤ 139 / 140 + (3 * Real.sqrt 2 - 13 / 4) by linarith)]

lemma second_envelope_cap : pairEnvelope ((8 : ℝ) / 5) ≤ ((169 : ℝ) / 175) ^ 2 := by
  have hi : 1 - ((8 : ℝ) / 5 - Real.sqrt 2) ^ 2 =
      (16 : ℝ) / 5 * Real.sqrt 2 - 89 / 25 := by nlinarith [sqrt_two_sq]
  have hlo : 0 ≤ (16 : ℝ) / 5 * Real.sqrt 2 - 89 / 25 := by
    linarith [sqrt_two_gt_seven_fifths]
  have hhi : (16 : ℝ) / 5 * Real.sqrt 2 - 89 / 25 ≤ (169 : ℝ) / 175 := by
    linarith [sqrt_two_lt_99_70]
  dsimp [pairEnvelope]
  rw [hi]
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi)
    (show 0 ≤ 169 / 175 + ((16 : ℝ) / 5 * Real.sqrt 2 - 89 / 25) by linarith)]

lemma first_height_cap : twoUpperHeight ((8 : ℝ) / 5) ≤ (13 : ℝ) / 320 := by
  dsimp [twoUpperHeight]
  norm_num
  linarith [sqrt_two_gt_seven_fifths]

lemma second_height_cap : twoUpperHeight ((21 : ℝ) / 10) ≤ (1297 : ℝ) / 4410 := by
  dsimp [twoUpperHeight]
  norm_num
  linarith [sqrt_two_lt_99_70]

/-- This is the final strict estimate in Part IV.  The box equations supply
`E ≤ pairEnvelope t`, `z ≤ 5 - 3 sqrt 2`, and `x ≤ twoUpperHeight t`. -/
theorem two_upper_normalized_bound (t x z E : ℝ)
    (ht : (3 : ℝ) / 2 < t) (ht' : t < (21 : ℝ) / 10)
    (hx : 0 ≤ x) (hx' : x ≤ twoUpperHeight t)
    (hz : 0 ≤ z) (hz' : z ≤ 5 - 3 * Real.sqrt 2)
    (hE : E ≤ pairEnvelope t) : E + z * x ^ 2 < 1 := by
  have htlim : t ≤ Real.sqrt 2 + 1 := by linarith [sqrt_two_gt_seven_fifths]
  by_cases hsplit : t ≤ (8 : ℝ) / 5
  · have hE' : E ≤ ((139 : ℝ) / 140) ^ 2 :=
      le_trans hE (le_trans
        (pairEnvelope_antitone (3 / 2) t (by linarith [sqrt_two_lt_99_70])
          (le_of_lt ht) htlim) first_envelope_cap)
    have hxcap : x ≤ (13 : ℝ) / 320 :=
      le_trans hx' (le_trans (height_mono t (8 / 5) (le_of_lt ht) hsplit) first_height_cap)
    have hzcap : z ≤ (4 : ℝ) / 5 := by linarith [sqrt_two_gt_seven_fifths]
    have hxsq : x ^ 2 ≤ ((13 : ℝ) / 320) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxcap) (show 0 ≤ 13 / 320 + x by linarith)]
    have hp := mul_le_mul hxsq hzcap hz (by norm_num : 0 ≤ ((13 : ℝ) / 320) ^ 2)
    nlinarith only [hE', hp]
  · have hsplit' : (8 : ℝ) / 5 ≤ t := le_of_not_ge hsplit
    have hE' : E ≤ ((169 : ℝ) / 175) ^ 2 :=
      le_trans hE (le_trans
        (pairEnvelope_antitone (8 / 5) t (by linarith [sqrt_two_lt_99_70])
          hsplit' htlim) second_envelope_cap)
    have hxcap : x ≤ (1297 : ℝ) / 4410 :=
      le_trans hx' (le_trans (height_mono t (21 / 10) (le_of_lt ht) (le_of_lt ht'))
        second_height_cap)
    have hzcap : z ≤ (25 : ℝ) / 33 := by linarith [sqrt_two_gt_140_99]
    have hxsq : x ^ 2 ≤ ((1297 : ℝ) / 4410) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxcap) (show 0 ≤ 1297 / 4410 + x by linarith)]
    have hp := mul_le_mul hxsq hzcap hz (by norm_num : 0 ≤ ((1297 : ℝ) / 4410) ^ 2)
    nlinarith only [hE', hp]

end DeficitCritical
end ShieldsKazarinoff
