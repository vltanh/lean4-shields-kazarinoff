import ShieldsKazarinoff.DeficitScalar

/-!
# The pair-vertex bound for a lower face of the deficit box

This is Part II, Section 5 of the analytic manuscript. All identities are
polynomial identities; the positivity argument is a completed square.
Uncompiled draft. No sampled values or interval certificate is used.
-/

noncomputable section
open scoped BigOperators

namespace ShieldsKazarinoff.DeficitPair

def Q0 (t : ℝ) : ℝ :=
  Real.sqrt 2 * t ^ 4 - 2 * t ^ 3 - 7 * Real.sqrt 2 * t ^ 2 + 24 * t - 8 * Real.sqrt 2

def Q1 (t : ℝ) : ℝ :=
  -t ^ 3 - 12 * Real.sqrt 2 * t ^ 2 + 28 * t - 12 * Real.sqrt 2

def Q2 (t : ℝ) : ℝ := -4 * (Real.sqrt 2 * t ^ 2 - 4 * t + Real.sqrt 2)

def R (t : ℝ) : ℝ := Q0 t + Q1 t / 10

def J : ℝ := 44 * Real.sqrt 2 / 5 - 21 / 2
def B : ℝ := (8 - 4 * Real.sqrt 2) / 5
def C : ℝ := 184 / 5 - 26 * Real.sqrt 2

def energy (t q w : ℝ) : ℝ :=
  let d := kappa - (t + 1 / t) * q
  let e := (t - 1 / t) * w
  let c := t ^ 2 / 2 - 1 - 2 * w ^ 2
  (d - e) ^ 2 + (d + e) ^ 2 + 2 * c * (d - e) * (d + e)

lemma sqrt_two_cube : (Real.sqrt (2 : ℝ)) ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, sqrt_two_sq]

lemma sqrt_two_four : (Real.sqrt (2 : ℝ)) ^ 4 = 4 := by
  calc
    _ = ((Real.sqrt (2 : ℝ)) ^ 2) ^ 2 := by ring
    _ = 4 := by rw [sqrt_two_sq]; norm_num

lemma q1_negative (t : ℝ) (ht : 1 ≤ t) : Q1 t < 0 := by
  let u := t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have hconst : 27 - 24 * Real.sqrt 2 < 0 := by
    linarith [sqrt_two_gt_seven_fifths]
  have hlin : 25 - 24 * Real.sqrt 2 ≤ 0 := by
    linarith [sqrt_two_gt_seven_fifths]
  have hquad : 0 ≤ (3 + 12 * Real.sqrt 2) * u ^ 2 := by positivity
  have hcube : 0 ≤ u ^ 3 := pow_nonneg hu _
  have hline := mul_nonpos_of_nonpos_of_nonneg hlin hu
  have hid : Q1 t = (27 - 24 * Real.sqrt 2) +
      (25 - 24 * Real.sqrt 2) * u - (3 + 12 * Real.sqrt 2) * u ^ 2 - u ^ 3 := by
    dsimp [Q1, u]
    ring
  linarith

lemma q2_positive (t : ℝ) (ht : 1 ≤ t) (ht' : t < Real.sqrt 2 + 1) :
    0 < Q2 t := by
  have hl : 0 < t - (Real.sqrt 2 - 1) := by
    linarith [sqrt_two_lt_ten_sevenths]
  have hr : 0 < Real.sqrt 2 + 1 - t := sub_pos.mpr ht'
  have hid : Q2 t =
      4 * Real.sqrt 2 * (Real.sqrt 2 + 1 - t) * (t - (Real.sqrt 2 - 1)) := by
    dsimp [Q2]
    ring_nf
    simp only [sqrt_two_sq, sqrt_two_cube]
    ring
  rw [hid]
  positivity

lemma j_positive : 0 < J := by
  dsimp [J]
  linarith [sqrt_two_gt_seven_fifths]

lemma discriminant_identity : 4 * J * C - B ^ 2 =
    (59748 * Real.sqrt 2 - 84496) / 25 := by
  dsimp [J, B, C]
  ring_nf
  simp only [sqrt_two_sq]
  ring

lemma discriminant_positive : 0 < 4 * J * C - B ^ 2 := by
  rw [discriminant_identity]
  have hs : (84496 : ℝ) < 59748 * Real.sqrt 2 := by
    nlinarith [sqrt_two_sq, sqrt_two_pos]
  positivity

lemma completed_square_positive (u : ℝ) : 0 < J * u ^ 2 + B * u + C := by
  have hid : 4 * J * (J * u ^ 2 + B * u + C) =
      (2 * J * u + B) ^ 2 + (4 * J * C - B ^ 2) := by ring
  have hp : 0 < 4 * J * (J * u ^ 2 + B * u + C) := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) discriminant_positive
  exact (mul_pos_iff.mp hp).resolve_right (by
    rintro ⟨h, _⟩
    have : 0 < 4 * J := by positivity
    linarith) |>.2

lemma r_positive (t : ℝ) (ht : 1 ≤ t) : 0 < R t := by
  let u := t - 2
  let L := Real.sqrt 2 * u ^ 2 + (8 * Real.sqrt 2 - 21 / 10) * u +
    (79 * Real.sqrt 2 - 63) / 5
  have hu : -1 ≤ u := by dsimp [u]; linarith
  have hinner : 0 ≤ Real.sqrt 2 * u + 7 * Real.sqrt 2 - 21 / 10 := by
    have hm := mul_le_mul_of_nonneg_left hu sqrt_two_pos.le
    linarith [sqrt_two_gt_seven_fifths]
  have hL : J ≤ L := by
    have hp := mul_nonneg (show 0 ≤ u + 1 by linarith) hinner
    have hid : L - J = (u + 1) *
        (Real.sqrt 2 * u + 7 * Real.sqrt 2 - 21 / 10) := by
      dsimp [L, J]
      ring
    linarith
  have hid : R t = u ^ 2 * L + B * u + C := by
    dsimp [R, Q0, Q1, L, u, B, C]
    ring
  have hprod := mul_le_mul_of_nonneg_left hL (sq_nonneg u)
  have hpos := completed_square_positive u
  rw [hid]
  nlinarith

lemma bracket_positive (t h : ℝ) (ht : 1 ≤ t)
    (ht' : t < Real.sqrt 2 + 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 10) :
    0 < Q0 t + Q1 t * h + Q2 t * h ^ 2 + 4 * t * h ^ 3 := by
  have hq1 := q1_negative t ht
  have hq2 := q2_positive t ht ht'
  have hlinear : Q1 t / 10 ≤ Q1 t * h := by
    have hp := mul_nonneg (neg_nonneg.mpr hq1.le) (sub_nonneg.mpr hh')
    nlinarith
  have hquad : 0 ≤ Q2 t * h ^ 2 := mul_nonneg hq2.le (sq_nonneg h)
  have hcubic : 0 ≤ 4 * t * h ^ 3 := by positivity
  have hR := r_positive t ht
  dsimp [R] at hR
  linarith

/-- Clearing the single denominator produces the printed difference
factorization. The hyperbolic relation is used only as `w²=q²-1`. -/
lemma difference_identity (t q w : ℝ) (ht : t ≠ 0) (hqw : q ^ 2 - w ^ 2 = 1) :
    (1 - (t - Real.sqrt 2) ^ 2) ^ 2 - energy t q w =
      (4 * (q - 1) / t) *
        (Q0 t + Q1 t * (q - 1) + Q2 t * (q - 1) ^ 2 + 4 * t * (q - 1) ^ 3) := by
  have hw : w ^ 2 = q ^ 2 - 1 := by linarith
  have henergy : energy t q w =
      (t ^ 2 - 4 * w ^ 2) * (kappa - (t + 1 / t) * q) ^ 2 +
        (4 - t ^ 2 + 4 * w ^ 2) * (t - 1 / t) ^ 2 * w ^ 2 := by
    dsimp [energy]
    ring
  rw [henergy, hw]
  dsimp [Q0, Q1, Q2, kappa]
  field_simp [ht]
  ring_nf
  simp only [sqrt_two_sq, sqrt_two_cube, sqrt_two_four]
  ring

theorem pair_vertex_comparison (t q w : ℝ)
    (ht : 1 ≤ t) (ht' : t < Real.sqrt 2 + 1)
    (hq : 1 ≤ q) (hq' : q < 11 / 10)
    (hqw : q ^ 2 - w ^ 2 = 1) :
    energy t q w ≤ (1 - (t - Real.sqrt 2) ^ 2) ^ 2 := by
  have htpos : 0 < t := by linarith
  have hb := bracket_positive t (q - 1) ht ht'
    (by linarith) (by linarith)
  have hfactor : 0 ≤ 4 * (q - 1) / t := by positivity
  have hp := mul_nonneg hfactor hb.le
  have hid := difference_identity t q w (ne_of_gt htpos) hqw
  linarith

theorem pair_vertex_comparison_strict (t q w : ℝ)
    (ht : 1 ≤ t) (ht' : t < Real.sqrt 2 + 1)
    (hq : 1 < q) (hq' : q < 11 / 10)
    (hqw : q ^ 2 - w ^ 2 = 1) :
    energy t q w < (1 - (t - Real.sqrt 2) ^ 2) ^ 2 := by
  have htpos : 0 < t := by linarith
  have hb := bracket_positive t (q - 1) ht ht'
    (by linarith) (by linarith)
  have hfactor : 0 < 4 * (q - 1) / t := by positivity
  have hp := mul_pos hfactor hb
  have hid := difference_identity t q w (ne_of_gt htpos) hqw
  linarith

lemma comparison_base (t : ℝ) (ht : 1 ≤ t) (ht' : t < Real.sqrt 2 + 1) :
    0 ≤ 1 - (t - Real.sqrt 2) ^ 2 ∧ 1 - (t - Real.sqrt 2) ^ 2 ≤ 1 := by
  have hl : 0 < t - Real.sqrt 2 + 1 := by
    linarith [sqrt_two_lt_ten_sevenths]
  have hr : 0 < Real.sqrt 2 + 1 - t := by linarith
  have hp := mul_pos hl hr
  constructor <;> nlinarith [sq_nonneg (t - Real.sqrt 2)]

theorem pair_vertex_le_one (t q w : ℝ)
    (ht : 1 ≤ t) (ht' : t < Real.sqrt 2 + 1)
    (hq : 1 ≤ q) (hq' : q < 11 / 10)
    (hqw : q ^ 2 - w ^ 2 = 1) : energy t q w ≤ 1 := by
  have h := pair_vertex_comparison t q w ht ht' hq hq' hqw
  have hb := comparison_base t ht ht'
  nlinarith

theorem pair_vertex_eq_one (t q w : ℝ)
    (ht : 1 ≤ t) (ht' : t < Real.sqrt 2 + 1)
    (hq : 1 ≤ q) (hq' : q < 11 / 10)
    (hqw : q ^ 2 - w ^ 2 = 1) (heq : energy t q w = 1) :
    t = Real.sqrt 2 ∧ q = 1 := by
  have hb := comparison_base t ht ht'
  have hcomp := pair_vertex_comparison t q w ht ht' hq hq' hqw
  have hqeq : q = 1 := by
    by_contra hneq
    have hqgt : 1 < q := lt_of_le_of_ne hq (Ne.symm hneq)
    have hs := pair_vertex_comparison_strict t q w ht ht' hqgt hq' hqw
    nlinarith
  have htzero : (t - Real.sqrt 2) ^ 2 = 0 := by nlinarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp htzero), hqeq⟩

end ShieldsKazarinoff.DeficitPair
