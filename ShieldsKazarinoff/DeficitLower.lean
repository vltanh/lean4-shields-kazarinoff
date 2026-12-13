module

public import ShieldsKazarinoff.DeficitPolynomial
public import ShieldsKazarinoff.DeficitPair
public import ShieldsKazarinoff.DeficitOptimization
public import ShieldsKazarinoff.DeficitSymmetry
public import ShieldsKazarinoff.DeficitInterior

/-! # Lower faces: complete normalized rectangle estimates -/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace DeficitLower

def a₀ : ℝ := kappa - 2
def L : ℝ := 6 - 3 * Real.sqrt 2
def d₀ (t : ℝ) : ℝ := kappa - t - 1 / t
def lambda₀ (t : ℝ) : ℝ := 6 - Real.sqrt 2 - Real.sqrt 2 * (t + 1 / t)
def c₀ (t : ℝ) : ℝ := t ^ 2 / 2 - 1

structure Parameters where
  t : ℝ
  q : ℝ
  w : ℝ
  t_pos : 0 < t
  q_ge_one : 1 ≤ q
  relation : q ^ 2 - w ^ 2 = 1
  cap_zero_pos : 0 < a₀ - 4 * w ^ 2
  cap_left_pos : 0 < kappa - (t + 1 / t) * q - (t - 1 / t) * w
  cap_right_pos : 0 < kappa - (t + 1 / t) * q + (t - 1 / t) * w
  cap_left_le : kappa - (t + 1 / t) * q - (t - 1 / t) * w ≤ a₀
  cap_right_le : kappa - (t + 1 / t) * q + (t - 1 / t) * w ≤ a₀

namespace Parameters

def d (p : Parameters) : ℝ := kappa - (p.t + 1 / p.t) * p.q
def e (p : Parameters) : ℝ := (p.t - 1 / p.t) * p.w
def a (p : Parameters) : ℝ := p.d - p.e
def b (p : Parameters) : ℝ := p.d + p.e
def c (p : Parameters) : ℝ := p.t ^ 2 / 2 - 1 - 2 * p.w ^ 2
def lam (p : Parameters) : ℝ := (a₀ - 4 * p.w ^ 2 + p.a + p.b) / Real.sqrt 2
def value (p : Parameters) (X Y : ℝ) : ℝ :=
  (1 - p.lam) * (X ^ 2 + Y ^ 2) + 2 * p.c * X * Y + p.lam * (p.a * X + p.b * Y)

lemma a_pos (p : Parameters) : 0 < p.a := p.cap_left_pos
lemma b_pos (p : Parameters) : 0 < p.b := p.cap_right_pos
lemma a_le (p : Parameters) : p.a ≤ a₀ := p.cap_left_le
lemma b_le (p : Parameters) : p.b ≤ a₀ := p.cap_right_le

lemma d_pos (p : Parameters) : 0 < p.d := by
  have ha := p.a_pos
  have hb := p.b_pos
  dsimp [a, b] at ha hb
  linarith

lemma d_le (p : Parameters) : p.d ≤ d₀ p.t := by
  have hp : 0 ≤ p.t + 1 / p.t :=
    add_nonneg p.t_pos.le (one_div_nonneg.mpr p.t_pos.le)
  have hmul := mul_nonneg hp (sub_nonneg.mpr p.q_ge_one)
  dsimp [d, d₀]
  nlinarith only [hmul]

lemma d₀_pos (p : Parameters) : 0 < d₀ p.t := lt_of_lt_of_le p.d_pos p.d_le

lemma t_lt (p : Parameters) : p.t < Real.sqrt 2 + 1 :=
  (DeficitInterior.ratio_cap_interval p.t p.t_pos p.d₀_pos).2

lemma q_lt (p : Parameters) : p.q < (11 : ℝ) / 10 := by
  have hz := p.cap_zero_pos
  dsimp [a₀, kappa] at hz
  by_contra! hq
  have hsq := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ p.q + 11 / 10 by
    linarith [p.q_ge_one])
  nlinarith only [hz, p.relation, hsq, sqrt_two_lt_99_70]

lemma lam_pos (p : Parameters) : 0 < p.lam := by
  exact div_pos (by linarith [p.cap_zero_pos, p.a_pos, p.b_pos]) sqrt_two_pos

lemma lam_le_L (p : Parameters) : p.lam ≤ L := by
  apply (div_le_iff₀ sqrt_two_pos).2
  have ha := p.a_le
  have hb := p.b_le
  dsimp [a₀, L, kappa] at ha hb ⊢
  nlinarith [sq_nonneg p.w, sqrt_two_sq]

lemma lam_lt_two (p : Parameters) : p.lam < 2 := by
  have h := p.lam_le_L
  dsimp [L] at h
  linarith [sqrt_two_gt_seven_fifths]

lemma lam_le (p : Parameters) : p.lam ≤ lambda₀ p.t := by
  have hid : lambda₀ p.t * Real.sqrt 2 = a₀ + 2 * d₀ p.t := by
    dsimp [lambda₀, a₀, d₀, kappa]
    ring_nf
    simp only [sqrt_two_sq]
    <;> ring
  apply (div_le_iff₀ sqrt_two_pos).2
  rw [hid]
  have hd := p.d_le
  dsimp [a, b]
  nlinarith [sq_nonneg p.w]

lemma c_le (p : Parameters) : p.c ≤ c₀ p.t := by
  dsimp [c, c₀]
  nlinarith [sq_nonneg p.w]

lemma sum_caps_le (p : Parameters) : p.a + p.b ≤ 2 * d₀ p.t := by
  have hd := p.d_le
  dsimp [a, b]
  linarith

lemma variance_nonneg (p : Parameters) (X Y : ℝ)
    (hX : X ∈ Icc 0 p.a) (hY : Y ∈ Icc 0 p.b) :
    0 ≤ X * (p.a - X) + Y * (p.b - Y) :=
  add_nonneg (mul_nonneg hX.1 (sub_nonneg.mpr hX.2))
    (mul_nonneg hY.1 (sub_nonneg.mpr hY.2))

lemma a_sq_lt_one (p : Parameters) : p.a ^ 2 < 1 := by
  have h := p.a_le
  have hsmall := cap_bound_lt_one
  change kappa - 2 < 1 at hsmall
  dsimp [a₀] at h
  nlinarith [p.a_pos]

lemma b_sq_lt_one (p : Parameters) : p.b ^ 2 < 1 := by
  have h := p.b_le
  have hsmall := cap_bound_lt_one
  change kappa - 2 < 1 at hsmall
  dsimp [a₀] at h
  nlinarith [p.b_pos]

end Parameters

lemma a₀_pos : 0 < a₀ := by dsimp [a₀]; linarith [kappa_gt_two]
lemma L_gt_three_halves : (3 : ℝ) / 2 < L := by dsimp [L]; linarith [sqrt_two_lt_ten_sevenths]
lemma L_lt_two : L < 2 := by dsimp [L]; linarith [sqrt_two_gt_seven_fifths]

lemma small_quadratic_identity (X Y : ℝ) :
    L ^ 2 * a₀ ^ 2 / (2 * L - 1) -
      ((1 - L) * (X ^ 2 + Y ^ 2) - X * Y + L * a₀ * (X + Y)) =
      ((2 * L - 1) * (X + Y) - 2 * L * a₀) ^ 2 / (4 * (2 * L - 1)) +
        (2 * L - 3) * (X - Y) ^ 2 / 4 := by
  let D := 2 * L - 1
  have hD : D ≠ 0 := by
    dsimp [D]
    linarith [L_gt_three_halves]
  change L ^ 2 * a₀ ^ 2 / D -
    ((1 - L) * (X ^ 2 + Y ^ 2) - X * Y + L * a₀ * (X + Y)) =
    (D * (X + Y) - 2 * L * a₀) ^ 2 / (4 * D) +
      (2 * L - 3) * (X - Y) ^ 2 / 4
  field_simp [hD]
  dsimp [D]
  ring

lemma small_constant_identity :
    L ^ 2 * a₀ ^ 2 / (2 * L - 1) = (3096 - 2160 * Real.sqrt 2) / 49 := by
  have hn : 2 * L - 1 ≠ 0 := by linarith [L_gt_three_halves]
  apply (div_eq_iff hn).2
  dsimp [L, a₀, kappa]
  ring_nf
  simp only [sqrt_two_sq, DeficitPair.sqrt_two_cube, DeficitPair.sqrt_two_four]
  <;> ring

theorem small_t_bound (p : Parameters) (ht : p.t ≤ 1) (X Y : ℝ)
    (hX : X ∈ Icc 0 p.a) (hY : Y ∈ Icc 0 p.b) : p.value X Y < 1 := by
  have hcross : p.c ≤ -(1 : ℝ) / 2 := by
    have ht2 := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1 + p.t by linarith [p.t_pos])
    dsimp [Parameters.c]
    nlinarith [sq_nonneg p.w]
  have hvariance := p.variance_nonneg X Y hX hY
  have hlam := mul_le_mul_of_nonneg_right p.lam_le_L hvariance
  have hcross' := mul_le_mul_of_nonneg_right hcross (mul_nonneg hX.1 hY.1)
  have ha := mul_le_mul_of_nonneg_right p.a_le hX.1
  have hb := mul_le_mul_of_nonneg_right p.b_le hY.1
  have hlin := mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (show 0 ≤ L by linarith [L_gt_three_halves])
  have hcomp : p.value X Y ≤
      (1 - L) * (X ^ 2 + Y ^ 2) - X * Y + L * a₀ * (X + Y) := by
    dsimp [Parameters.value]
    nlinarith only [hlam, hcross', hlin]
  have hid := small_quadratic_identity X Y
  have hsq₁ : 0 ≤ ((2 * L - 1) * (X + Y) - 2 * L * a₀) ^ 2 /
      (4 * (2 * L - 1)) := by
    apply div_nonneg (sq_nonneg _)
    linarith [L_gt_three_halves]
  have hsq₂ : 0 ≤ (2 * L - 3) * (X - Y) ^ 2 / 4 := by
    apply div_nonneg (mul_nonneg (by linarith [L_gt_three_halves]) (sq_nonneg _))
    norm_num
  have hbound : p.value X Y ≤ L ^ 2 * a₀ ^ 2 / (2 * L - 1) := by
    linarith only [hcomp, hid, hsq₁, hsq₂]
  rw [small_constant_identity] at hbound
  exact lt_of_le_of_lt hbound lowerSmallConstant_lt_one

lemma cap_linear_allocation (a b A B X Y : ℝ)
    (ha : a ≤ A) (hb : b ≤ A) (hab : a + b ≤ A + B)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    a * X + b * Y ≤ A * X + B * Y ∨ a * X + b * Y ≤ B * X + A * Y := by
  by_cases hxy : Y ≤ X
  · left
    have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_right hab hY
    nlinarith only [h₁, h₂]
  · right
    have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ Y - X by linarith)
    have h₂ := mul_le_mul_of_nonneg_right hab hX
    nlinarith only [h₁, h₂]

/-- The unconstrained maximum of a negative definite two-variable quadratic,
proved by a sum of two explicitly displayed squares. -/
lemma concave_quadratic_le (z c ell A B X Y : ℝ)
    (hz : 0 < z) (hD : 0 < z ^ 2 - c ^ 2) :
    -z * (X ^ 2 + Y ^ 2) + 2 * c * X * Y + ell * (A * X + B * Y) ≤
      ell ^ 2 * (z * (A ^ 2 + B ^ 2) + 2 * c * A * B) /
        (4 * (z ^ 2 - c ^ 2)) := by
  have hid : (z ^ 2 - c ^ 2) * (2 * z * X - 2 * c * Y - ell * A) ^ 2 +
      (2 * (z ^ 2 - c ^ 2) * Y - ell * (z * B + c * A)) ^ 2 =
      z * (ell ^ 2 * (z * (A ^ 2 + B ^ 2) + 2 * c * A * B) -
        4 * (z ^ 2 - c ^ 2) *
          (-z * (X ^ 2 + Y ^ 2) + 2 * c * X * Y + ell * (A * X + B * Y))) := by ring
  have hnonneg : 0 ≤ z *
      (ell ^ 2 * (z * (A ^ 2 + B ^ 2) + 2 * c * A * B) -
        4 * (z ^ 2 - c ^ 2) *
          (-z * (X ^ 2 + Y ^ 2) + 2 * c * X * Y + ell * (A * X + B * Y))) := by
    rw [← hid]
    exact add_nonneg (mul_nonneg (le_of_lt hD) (sq_nonneg _)) (sq_nonneg _)
  have hgap := (mul_nonneg_iff_of_pos_left hz).mp hnonneg
  apply (le_div_iff₀ (by positivity : 0 < 4 * (z ^ 2 - c ^ 2))).2
  nlinarith only [hgap]

lemma lambda₀_lower (t : ℝ) (ht : t ∈ Icc (1 : ℝ) (21 / 16)) :
    (3 : ℝ) / 2 < lambda₀ t := by
  have hr := DeficitSymmetry.ratio_monotone (21 / 16) t (by norm_num) ht.1 ht.2
  have hr' : t + 1 / t ≤ (697 : ℝ) / 336 := by
    convert hr using 1 <;> norm_num
  have hm := mul_le_mul_of_nonneg_left hr' sqrt_two_pos.le
  dsimp [lambda₀]
  nlinarith only [hm, sqrt_two_lt_99_70]

lemma c₀_bounds (t : ℝ) (ht : t ∈ Icc (1 : ℝ) (21 / 16)) :
    -(1 : ℝ) / 2 ≤ c₀ t ∧ c₀ t ≤ 0 := by
  have hl := mul_nonneg (sub_nonneg.mpr ht.1) (show 0 ≤ t + 1 by linarith [ht.1])
  have hu := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 21 / 16 + t by linarith [ht.1])
  dsimp [c₀]
  constructor <;> nlinarith only [hl, hu]

lemma determinant_positive (t : ℝ) (ht : t ∈ Icc (1 : ℝ) (21 / 16)) :
    0 < (lambda₀ t - 1) ^ 2 - c₀ t ^ 2 := by
  have hz := lambda₀_lower t ht
  obtain ⟨hc, hc'⟩ := c₀_bounds t ht
  have h₁ := mul_pos (show 0 < lambda₀ t - 1 - 1 / 2 by linarith)
    (show 0 < lambda₀ t - 1 + 1 / 2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 1 / 2 - c₀ t by linarith)
    (show 0 ≤ 1 / 2 + c₀ t by linarith)
  nlinarith only [h₁, h₂]

theorem middle_t_bound (p : Parameters) (ht : p.t ∈ Icc (1 : ℝ) (21 / 16))
    (X Y : ℝ) (hX : X ∈ Icc 0 p.a) (hY : Y ∈ Icc 0 p.b) : p.value X Y < 1 := by
  let B : ℝ := 2 * d₀ p.t - a₀
  have hsum : p.a + p.b ≤ a₀ + B := by dsimp [B]; linarith [p.sum_caps_le]
  have halloc := cap_linear_allocation p.a p.b a₀ B X Y p.a_le p.b_le hsum hX.1 hY.1
  have hvar := p.variance_nonneg X Y hX hY
  have hlam := mul_le_mul_of_nonneg_right p.lam_le hvar
  have hc := mul_le_mul_of_nonneg_right p.c_le (mul_nonneg hX.1 hY.1)
  have hell : 0 ≤ lambda₀ p.t := by linarith [lambda₀_lower p.t ht]
  have hz : 0 < lambda₀ p.t - 1 := by linarith [lambda₀_lower p.t ht]
  have hD := determinant_positive p.t ht
  have hM : DeficitPolynomial.comparisonNumerator p.t /
      (4 * DeficitPolynomial.comparisonDeterminant p.t) < 1 :=
    DeficitPolynomial.comparison_quotient_lt_one p.t ht hD
  rcases halloc with halloc | halloc
  · have hlin := mul_le_mul_of_nonneg_left halloc hell
    have hcomp : p.value X Y ≤
        -(lambda₀ p.t - 1) * (X ^ 2 + Y ^ 2) + 2 * c₀ p.t * X * Y +
          lambda₀ p.t * (a₀ * X + B * Y) := by
      dsimp [Parameters.value]
      nlinarith only [hlam, hc, hlin]
    have hquad := concave_quadratic_le (lambda₀ p.t - 1) (c₀ p.t)
      (lambda₀ p.t) a₀ B X Y hz hD
    have hquad' : p.value X Y ≤ DeficitPolynomial.comparisonNumerator p.t /
        (4 * DeficitPolynomial.comparisonDeterminant p.t) := by
      exact le_trans hcomp hquad
    exact lt_of_le_of_lt hquad' hM
  · have hlin := mul_le_mul_of_nonneg_left halloc hell
    have hcomp : p.value X Y ≤
        -(lambda₀ p.t - 1) * (X ^ 2 + Y ^ 2) + 2 * c₀ p.t * X * Y +
          lambda₀ p.t * (B * X + a₀ * Y) := by
      dsimp [Parameters.value]
      nlinarith only [hlam, hc, hlin]
    have hquad := concave_quadratic_le (lambda₀ p.t - 1) (c₀ p.t)
      (lambda₀ p.t) B a₀ X Y hz hD
    have heq : (lambda₀ p.t) ^ 2 *
        ((lambda₀ p.t - 1) * (B ^ 2 + a₀ ^ 2) + 2 * c₀ p.t * B * a₀) /
        (4 * ((lambda₀ p.t - 1) ^ 2 - c₀ p.t ^ 2)) =
        DeficitPolynomial.comparisonNumerator p.t /
          (4 * DeficitPolynomial.comparisonDeterminant p.t) := by
      dsimp [DeficitPolynomial.comparisonNumerator, DeficitPolynomial.comparisonDeterminant,
        DeficitPolynomial.symmetricLambda, DeficitPolynomial.symmetricCross,
        DeficitPolynomial.comparisonA, DeficitPolynomial.comparisonB,
        DeficitPolynomial.symmetricCap, B, lambda₀, c₀, a₀, d₀]
      ring
    rw [heq] at hquad
    exact lt_of_le_of_lt (le_trans hcomp hquad) hM

lemma reciprocal_sum_ge_two (t : ℝ) (ht : 0 < t) : 2 ≤ t + 1 / t := by
  have hid : (t + 1 / t - 2) * t = (t - 1) ^ 2 := by
    field_simp [ne_of_gt ht]
    <;> ring
  have hp : 0 ≤ (t + 1 / t - 2) * t := by rw [hid]; exact sq_nonneg _
  have h := (mul_nonneg_iff_of_pos_right ht).mp hp
  linarith

lemma d₀_antitone (t u : ℝ) (ht : 1 ≤ t) (htu : t ≤ u) : d₀ u ≤ d₀ t := by
  have hr := DeficitSymmetry.ratio_monotone u t (le_trans ht htu) ht htu
  dsimp [d₀]
  linarith

lemma lambda₀_antitone (t u : ℝ) (ht : 1 ≤ t) (htu : t ≤ u) :
    lambda₀ u ≤ lambda₀ t := by
  have hr := DeficitSymmetry.ratio_monotone u t (le_trans ht htu) ht htu
  have hm := mul_le_mul_of_nonneg_left hr sqrt_two_pos.le
  dsimp [lambda₀]
  linarith

lemma lambda₀_le_L (t : ℝ) (ht : 0 < t) : lambda₀ t ≤ L := by
  have hr := reciprocal_sum_ge_two t ht
  have hm := mul_le_mul_of_nonneg_left hr sqrt_two_pos.le
  dsimp [lambda₀, L]
  linarith

lemma high_critical_gap (p : Parameters) (ht : (21 : ℝ) / 16 ≤ p.t) :
    p.lam < 2 * (1 + p.c) := by
  have hw : p.w ^ 2 = p.q ^ 2 - 1 := by linarith [p.relation]
  have hid : p.lam - 2 * (1 + p.c) = lambda₀ p.t - p.t ^ 2 +
      (p.q - 1) * ((4 - 2 * Real.sqrt 2) * (p.q + 1) -
        Real.sqrt 2 * (p.t + 1 / p.t)) := by
    dsimp [Parameters.lam, Parameters.a, Parameters.b, Parameters.d,
      Parameters.e, Parameters.c, a₀, lambda₀, kappa]
    rw [hw]
    field_simp [ne_of_gt sqrt_two_pos, ne_of_gt p.t_pos]
    ring_nf
    simp only [sqrt_two_sq, DeficitPair.sqrt_two_cube]
    <;> ring
  have hq : p.q + 1 < (21 : ℝ) / 10 := by linarith [p.q_lt]
  have h₁ := mul_lt_mul_of_pos_left hq
    (show 0 < 4 - 2 * Real.sqrt 2 by linarith [sqrt_two_lt_ten_sevenths])
  have h₂ := mul_le_mul_of_nonneg_left (reciprocal_sum_ge_two p.t p.t_pos)
    sqrt_two_pos.le
  have hbracket : (4 - 2 * Real.sqrt 2) * (p.q + 1) -
      Real.sqrt 2 * (p.t + 1 / p.t) < 0 := by
    nlinarith [sqrt_two_gt_seven_fifths]
  have hprod := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr p.q_ge_one) (le_of_lt hbracket)
  have hlambda := lambda₀_antitone (21 / 16) p.t (by norm_num) ht
  have ht2 : ((21 : ℝ) / 16) ^ 2 ≤ p.t ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ p.t + 21 / 16 by linarith)
    nlinarith only [h]
  have hbase : lambda₀ ((21 : ℝ) / 16) - ((21 : ℝ) / 16) ^ 2 < 0 := by
    dsimp [lambda₀]
    norm_num
    nlinarith [sqrt_two_gt_140_99]
  linarith only [hid, hprod, hlambda, ht2, hbase]

lemma weighted_caps_bound (a b A S z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ A) (hb' : b ≤ A)
    (hS : a + b ≤ S) (hSA : A ≤ S) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    a ^ 2 + z * b ^ 2 ≤ A ^ 2 + z * (S - A) ^ 2 := by
  have hA : 0 ≤ A := le_trans ha ha'
  by_cases hsum : a + b ≤ A
  · have hsq := mul_nonneg (sub_nonneg.mpr hsum)
      (show 0 ≤ A + (a + b) by linarith)
    have hzsq := mul_le_mul_of_nonneg_right hz' (sq_nonneg b)
    have hcross := mul_nonneg ha hb
    have hrest := mul_nonneg hz (sq_nonneg (S - A))
    nlinarith only [hsq, hzsq, hcross, hrest]
  · have hsum' : A ≤ a + b := le_of_not_ge hsum
    have hfactor : 0 ≤ (1 - z) * (A + a) + 2 * z * (A - b) := by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz') (add_nonneg hA ha))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hb'))
    have hgap := mul_nonneg (sub_nonneg.mpr ha') hfactor
    have hid : A ^ 2 + z * (a + b - A) ^ 2 - (a ^ 2 + z * b ^ 2) =
        (A - a) * ((1 - z) * (A + a) + 2 * z * (A - b)) := by ring
    have hfirst : a ^ 2 + z * b ^ 2 ≤ A ^ 2 + z * (a + b - A) ^ 2 := by
      linarith only [hgap, hid]
    have hsquare : (a + b - A) ^ 2 ≤ (S - A) ^ 2 := by
      have h := mul_nonneg (show 0 ≤ S - (a + b) by linarith)
        (show 0 ≤ (S - A) + (a + b - A) by linarith)
      nlinarith only [h]
    have hlast := mul_le_mul_of_nonneg_left hsquare hz
    linarith only [hfirst, hlast]

lemma cut_sum_cap : a₀ ≤ 2 * d₀ ((21 : ℝ) / 16) := by
  dsimp [a₀, d₀, kappa]
  norm_num
  linarith [sqrt_two_gt_seven_fifths]

lemma edge_constant_identity :
    a₀ ^ 2 + (lambda₀ ((21 : ℝ) / 16) - 1) *
      (2 * d₀ ((21 : ℝ) / 16) - a₀) ^ 2 =
      (1203635 : ℝ) / 9408 - (851285401 : ℝ) / 9483264 * Real.sqrt 2 := by
  dsimp [a₀, lambda₀, d₀, kappa]
  norm_num
  ring_nf
  simp only [sqrt_two_sq, DeficitPair.sqrt_two_cube]
  <;> ring

lemma high_edge_cap (p : Parameters) (ht : (21 : ℝ) / 16 ≤ p.t)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ a₀) (hb' : b ≤ a₀)
    (hs : a + b = p.a + p.b) (hlam : 1 < p.lam) :
    a ^ 2 + (p.lam - 1) * b ^ 2 < 1 := by
  let z : ℝ := lambda₀ ((21 : ℝ) / 16) - 1
  have hz : 0 ≤ z := by
    dsimp [z]
    linarith [lambda₀_lower (21 / 16) (by constructor <;> norm_num)]
  have hz' : z ≤ 1 := by
    have h := lambda₀_le_L (21 / 16) (by norm_num)
    dsimp [z]
    linarith [L_lt_two]
  have hlam : p.lam - 1 ≤ z := by
    have h := lambda₀_antitone (21 / 16) p.t (by norm_num) ht
    dsimp [z]
    linarith [p.lam_le]
  have hsum : a + b ≤ 2 * d₀ ((21 : ℝ) / 16) := by
    rw [hs]
    have h := d₀_antitone (21 / 16) p.t (by norm_num) ht
    linarith [p.sum_caps_le]
  have hquad := weighted_caps_bound a b a₀ (2 * d₀ (21 / 16)) z
    ha hb ha' hb' hsum cut_sum_cap hz hz'
  have hzmul := mul_le_mul_of_nonneg_right hlam (sq_nonneg b)
  have hbound : a ^ 2 + (p.lam - 1) * b ^ 2 ≤
      a₀ ^ 2 + (lambda₀ ((21 : ℝ) / 16) - 1) *
        (2 * d₀ ((21 : ℝ) / 16) - a₀) ^ 2 := by
    linarith only [hquad, hzmul]
  rw [edge_constant_identity] at hbound
  exact lt_of_le_of_lt hbound lowerEdgeConstant_lt_one

lemma axis_right_bound (p : Parameters) (Y : ℝ) (hY : Y ∈ Icc 0 p.b) :
    p.value 0 Y ≤ p.b ^ 2 := by
  have h₁ : 0 ≤ p.b - Y := sub_nonneg.mpr hY.2
  have h₂ : 0 ≤ (p.b - Y) + (2 - p.lam) * Y :=
    add_nonneg h₁ (mul_nonneg (by linarith [p.lam_lt_two]) hY.1)
  have hp := mul_nonneg h₁ h₂
  dsimp [Parameters.value]
  nlinarith only [hp]

lemma axis_left_bound (p : Parameters) (X : ℝ) (hX : X ∈ Icc 0 p.a) :
    p.value X 0 ≤ p.a ^ 2 := by
  have h₁ : 0 ≤ p.a - X := sub_nonneg.mpr hX.2
  have h₂ : 0 ≤ (p.a - X) + (2 - p.lam) * X :=
    add_nonneg h₁ (mul_nonneg (by linarith [p.lam_lt_two]) hX.1)
  have hp := mul_nonneg h₁ h₂
  dsimp [Parameters.value]
  nlinarith only [hp]

lemma corner_le_one (p : Parameters) (ht : 1 ≤ p.t) : p.value p.a p.b ≤ 1 := by
  have hid : p.value p.a p.b = DeficitPair.energy p.t p.q p.w := by
    dsimp [Parameters.value, Parameters.a, Parameters.b, Parameters.d,
      Parameters.e, Parameters.c, DeficitPair.energy]
    ring
  rw [hid]
  exact DeficitPair.pair_vertex_le_one p.t p.q p.w ht p.t_lt p.q_ge_one p.q_lt p.relation

lemma quadratic_interval_le (f : ℝ → ℝ) (a A B C M : ℝ)
    (hf : ∀ x, f x = A * x ^ 2 + B * x + C)
    (ha : 0 < a) (hA : 0 ≤ A) (h0 : f 0 ≤ M) (h1 : f a ≤ M)
    (x : ℝ) (hx : x ∈ Icc 0 a) : f x ≤ M := by
  rw [hf] at h0 h1 ⊢
  norm_num at h0
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2)
    (show C - M ≤ 0 by linarith)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hx.1
    (show A * a ^ 2 + B * a + C - M ≤ 0 by linarith)
  have h₂ : 0 ≤ A * a * x * (a - x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA ha.le) hx.1) (sub_nonneg.mpr hx.2)
  have hscale : a * (A * x ^ 2 + B * x + C - M) ≤ 0 := by
    nlinarith only [h₀, h₁, h₂]
  have h := nonpos_of_mul_nonpos_right hscale ha
  linarith

lemma convex_rectangle_bound (p : Parameters) (hlam : p.lam ≤ 1) (ht : 1 ≤ p.t)
    (X Y : ℝ) (hX : X ∈ Icc 0 p.a) (hY : Y ∈ Icc 0 p.b) : p.value X Y ≤ 1 := by
  have hedge : p.value X p.b ≤ 1 := by
    apply quadratic_interval_le (fun x => p.value x p.b) p.a (1 - p.lam)
      (2 * p.c * p.b + p.lam * p.a)
      ((1 - p.lam) * p.b ^ 2 + p.lam * p.b ^ 2) 1
    · intro x
      dsimp [Parameters.value]
      ring
    · exact p.a_pos
    · linarith
    · exact le_trans (axis_right_bound p p.b ⟨p.b_pos.le, le_rfl⟩) p.b_sq_lt_one.le
    · exact corner_le_one p ht
    · exact hX
  apply quadratic_interval_le (fun y => p.value X y) p.b (1 - p.lam)
    (2 * p.c * X + p.lam * p.b)
    ((1 - p.lam) * X ^ 2 + p.lam * p.a * X) 1
  · intro y
    dsimp [Parameters.value]
    ring
  · exact p.b_pos
  · linarith
  · exact le_trans (axis_left_bound p X hX) p.a_sq_lt_one.le
  · exact hedge
  · exact hY

def leftGradient (p : Parameters) (X Y : ℝ) : ℝ :=
  2 * (1 - p.lam) * X + 2 * p.c * Y + p.lam * p.a
def rightGradient (p : Parameters) (X Y : ℝ) : ℝ :=
  2 * (1 - p.lam) * Y + 2 * p.c * X + p.lam * p.b

lemma left_update_identity (p : Parameters) (X Y t : ℝ) :
    p.value (X + t) Y = p.value X Y + leftGradient p X Y * t + (1 - p.lam) * t ^ 2 := by
  dsimp [Parameters.value, leftGradient]
  ring

lemma right_update_identity (p : Parameters) (X Y t : ℝ) :
    p.value X (Y + t) = p.value X Y + rightGradient p X Y * t + (1 - p.lam) * t ^ 2 := by
  dsimp [Parameters.value, rightGradient]
  ring

lemma left_gradient_zero (p : Parameters) (X Y : ℝ)
    (hY : Y ∈ Icc 0 p.b) (hX0 : 0 < X) (hXa : X < p.a)
    (hm : ∀ U V, U ∈ Icc 0 p.a → V ∈ Icc 0 p.b → p.value U V ≤ p.value X Y) :
    leftGradient p X Y = 0 := by
  apply le_antisymm
  · apply quadratic_slope_nonpos (b := 1 - p.lam) (sub_pos.mpr hXa)
    intro t ht ht'
    have h := hm (X + t) Y (by constructor <;> linarith) hY
    rw [left_update_identity] at h
    linarith
  · apply quadratic_slope_nonneg (b := 1 - p.lam) hX0
    intro t ht ht'
    have h := hm (X + t) Y (by constructor <;> linarith) hY
    rw [left_update_identity] at h
    linarith

lemma right_gradient_zero (p : Parameters) (X Y : ℝ)
    (hX : X ∈ Icc 0 p.a) (hY0 : 0 < Y) (hYb : Y < p.b)
    (hm : ∀ U V, U ∈ Icc 0 p.a → V ∈ Icc 0 p.b → p.value U V ≤ p.value X Y) :
    rightGradient p X Y = 0 := by
  apply le_antisymm
  · apply quadratic_slope_nonpos (b := 1 - p.lam) (sub_pos.mpr hYb)
    intro t ht ht'
    have h := hm X (Y + t) hX (by constructor <;> linarith)
    rw [right_update_identity] at h
    linarith
  · apply quadratic_slope_nonneg (b := 1 - p.lam) hY0
    intro t ht ht'
    have h := hm X (Y + t) hX (by constructor <;> linarith)
    rw [right_update_identity] at h
    linarith

lemma both_free_impossible (p : Parameters) (ht : (21 : ℝ) / 16 ≤ p.t)
    (X Y : ℝ) (hX : X ∈ Icc 0 p.a) (hY : Y ∈ Icc 0 p.b)
    (hXpos : 0 < X) (hYpos : 0 < Y)
    (hgX : leftGradient p X Y = 0) (hgY : rightGradient p X Y = 0) : False := by
  have hsum : 0 < p.a + p.b := add_pos p.a_pos p.b_pos
  have hlamsum := mul_pos p.lam_pos hsum
  have hcrit : 2 * (p.lam - 1 - p.c) * (X + Y) = p.lam * (p.a + p.b) := by
    dsimp [leftGradient, rightGradient] at hgX hgY
    nlinarith only [hgX, hgY]
  have hU : 0 < p.lam - 1 - p.c := by
    by_contra hbad
    have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hbad)
      (show 0 ≤ X + Y by linarith)
    nlinarith only [hcrit, hprod, hlamsum]
  have hfeasible : X + Y ≤ p.a + p.b := add_le_add hX.2 hY.2
  have hprod := mul_le_mul_of_nonneg_left hfeasible (le_of_lt hU)
  have hscaled : p.lam * (p.a + p.b) ≤
      (2 * (p.lam - 1 - p.c)) * (p.a + p.b) := by
    nlinarith only [hcrit, hprod]
  have hcancel := (mul_le_mul_iff_left₀ hsum).mp hscaled
  have hgap := high_critical_gap p ht
  linarith only [hcancel, hgap]

lemma left_upper_value (p : Parameters) (Y : ℝ) (hg : rightGradient p p.a Y = 0) :
    p.value p.a Y = p.a ^ 2 + (p.lam - 1) * Y ^ 2 := by
  have h := congrArg (fun z : ℝ => z * Y) hg
  dsimp [rightGradient] at h
  dsimp [Parameters.value]
  nlinarith only [h]

lemma right_upper_value (p : Parameters) (X : ℝ) (hg : leftGradient p X p.b = 0) :
    p.value X p.b = p.b ^ 2 + (p.lam - 1) * X ^ 2 := by
  have h := congrArg (fun z : ℝ => z * X) hg
  dsimp [leftGradient] at h
  dsimp [Parameters.value]
  nlinarith only [h]

lemma exists_rectangle_max (p : Parameters) :
    ∃ X Y : ℝ, X ∈ Icc 0 p.a ∧ Y ∈ Icc 0 p.b ∧
      ∀ U V, U ∈ Icc 0 p.a → V ∈ Icc 0 p.b → p.value U V ≤ p.value X Y := by
  let upper : Fin 2 → ℝ := ![p.a, p.b]
  have hu : (0 : Fin 2 → ℝ) ≤ upper := by
    intro i
    fin_cases i <;> simp [upper, p.a_pos.le, p.b_pos.le]
  have hne : (Icc (0 : Fin 2 → ℝ) upper).Nonempty := ⟨0, le_rfl, hu⟩
  have hcont : Continuous (fun v : Fin 2 → ℝ => p.value (v 0) (v 1)) := by
    dsimp [Parameters.value]
    fun_prop
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : Fin 2 → ℝ) upper)).exists_isMaxOn hne hcont.continuousOn
  refine ⟨v 0, v 1, ?_, ?_, ?_⟩
  · simpa [upper] using And.intro (hv.1 0) (hv.2 0)
  · simpa [upper] using And.intro (hv.1 1) (hv.2 1)
  · intro U V hU hV
    have hm : (![U, V] : Fin 2 → ℝ) ∈ Icc 0 upper := by
      constructor
      · intro i
        fin_cases i
        · simpa [upper] using hU.1
        · simpa [upper] using hV.1
      · intro i
        fin_cases i
        · simpa [upper] using hU.2
        · simpa [upper] using hV.2
    simpa using hmax hm

theorem high_t_bound (p : Parameters) (ht : (21 : ℝ) / 16 ≤ p.t)
    (U V : ℝ) (hU : U ∈ Icc 0 p.a) (hV : V ∈ Icc 0 p.b) : p.value U V ≤ 1 := by
  have ht1 : 1 ≤ p.t := by linarith
  by_cases hlam : p.lam ≤ 1
  · exact convex_rectangle_bound p hlam ht1 U V hU hV
  have hlam' : 1 < p.lam := lt_of_not_ge hlam
  obtain ⟨X, Y, hX, hY, hm⟩ := exists_rectangle_max p
  apply le_trans (hm U V hU hV)
  by_cases hX0 : X = 0
  · subst X
    exact le_trans (axis_right_bound p Y hY) p.b_sq_lt_one.le
  by_cases hY0 : Y = 0
  · subst Y
    exact le_trans (axis_left_bound p X hX) p.a_sq_lt_one.le
  have hXpos : 0 < X := lt_of_le_of_ne hX.1 (Ne.symm hX0)
  have hYpos : 0 < Y := lt_of_le_of_ne hY.1 (Ne.symm hY0)
  by_cases hXa : X = p.a
  · subst X
    by_cases hYb : Y = p.b
    · subst Y
      exact corner_le_one p ht1
    · have hg := right_gradient_zero p p.a Y ⟨p.a_pos.le, le_rfl⟩ hYpos
        (lt_of_le_of_ne hY.2 hYb) hm
      rw [left_upper_value p Y hg]
      have hsq : Y ^ 2 ≤ p.b ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hY.2) (show 0 ≤ p.b + Y by linarith [p.b_pos])]
      have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ p.lam - 1 by linarith)
      have hc := high_edge_cap p ht p.a p.b p.a_pos.le p.b_pos.le p.a_le p.b_le rfl hlam'
      linarith only [hp, hc]
  · by_cases hYb : Y = p.b
    · subst Y
      have hg := left_gradient_zero p X p.b ⟨p.b_pos.le, le_rfl⟩ hXpos
        (lt_of_le_of_ne hX.2 hXa) hm
      rw [right_upper_value p X hg]
      have hsq : X ^ 2 ≤ p.a ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hX.2) (show 0 ≤ p.a + X by linarith [p.a_pos])]
      have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ p.lam - 1 by linarith)
      have hc := high_edge_cap p ht p.b p.a p.b_pos.le p.a_pos.le p.b_le p.a_le
        (by ring) hlam'
      linarith only [hp, hc]
    · have hgX := left_gradient_zero p X Y hY hXpos (lt_of_le_of_ne hX.2 hXa) hm
      have hgY := right_gradient_zero p X Y hX hYpos (lt_of_le_of_ne hY.2 hYb) hm
      exact False.elim (both_free_impossible p ht X Y hX hY hXpos hYpos hgX hgY)

theorem rectangle_bound (p : Parameters) (X Y : ℝ)
    (hX : X ∈ Icc 0 p.a) (hY : Y ∈ Icc 0 p.b) : p.value X Y ≤ 1 := by
  by_cases hsmall : p.t ≤ 1
  · exact (small_t_bound p hsmall X Y hX hY).le
  by_cases hmiddle : p.t ≤ (21 : ℝ) / 16
  · exact (middle_t_bound p ⟨le_of_not_ge hsmall, hmiddle⟩ X Y hX hY).le
  · exact high_t_bound p (le_of_not_ge hmiddle) X Y hX hY

/-- Normalize a lower face by the positive geometric mean of its other two
relation coefficients. No exponential or hyperbolic-function API is needed. -/
theorem normalized_parameters (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) :
    ∃ p : Parameters,
      p.t = d.beta 0 / Real.sqrt (d.beta 1 * d.beta 2) ∧
      p.q = (d.beta 1 + d.beta 2) / (2 * Real.sqrt (d.beta 1 * d.beta 2)) ∧
      p.w = (d.beta 1 - d.beta 2) / (2 * Real.sqrt (d.beta 1 * d.beta 2)) ∧
      triCap d.beta 0 = a₀ - 4 * p.w ^ 2 ∧
      triCap d.beta 1 = p.a ∧ triCap d.beta 2 = p.b ∧
      triGram d.beta 1 2 = p.c ∧ boxLambda d.beta = p.lam ∧
      (d.beta 0 * triCap d.beta 0 - d.beta 1 * triCap d.beta 1 -
          d.beta 2 * triCap d.beta 2) / Real.sqrt (d.beta 1 * d.beta 2) =
        kappa * (p.t - 2 * p.q) + 2 / p.t := by
  let H : ℝ := Real.sqrt (d.beta 1 * d.beta 2)
  let t : ℝ := d.beta 0 / H
  let q : ℝ := (d.beta 1 + d.beta 2) / (2 * H)
  let w : ℝ := (d.beta 1 - d.beta 2) / (2 * H)
  have hH : 0 < H := Real.sqrt_pos.2 (mul_pos (d.beta_pos 1) (d.beta_pos 2))
  have hH2 : H ^ 2 = d.beta 1 * d.beta 2 :=
    Real.sq_sqrt (le_of_lt (mul_pos (d.beta_pos 1) (d.beta_pos 2)))
  have hH4 : H ^ 4 = d.beta 1 ^ 2 * d.beta 2 ^ 2 := by
    calc
      _ = (H ^ 2) ^ 2 := by ring
      _ = _ := by rw [hH2]; ring
  have hn0 := ne_of_gt (d.beta_pos 0)
  have hn1 := ne_of_gt (d.beta_pos 1)
  have hn2 := ne_of_gt (d.beta_pos 2)
  have hnH := ne_of_gt hH
  have ht : 0 < t := div_pos (d.beta_pos 0) hH
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * H)).2
    by_contra hbad
    have hprod := mul_pos
      (show 0 < 2 * H - (d.beta 1 + d.beta 2) by linarith)
      (show 0 < 2 * H + (d.beta 1 + d.beta 2) by linarith [d.beta_pos 1, d.beta_pos 2])
    nlinarith [sq_nonneg (d.beta 1 - d.beta 2)]
  have hqw : q ^ 2 - w ^ 2 = 1 := by
    dsimp [q, w]
    field_simp [hnH]
    nlinarith only [hH2]
  have hcap0 : triCap d.beta 0 = a₀ - 4 * w ^ 2 := by
    dsimp [triCap, triCoefficient, a₀, w]
    norm_num
    field_simp [hn1, hn2, hnH]
    ring_nf
    simp only [hH2, hH4]
    <;> ring
  have hcap1 : triCap d.beta 1 =
      kappa - (t + 1 / t) * q - (t - 1 / t) * w := by
    dsimp [triCap, triCoefficient, t, q, w]
    norm_num
    field_simp [hn0, hn1, hn2, hnH]
    ring_nf
    simp only [hH2, hH4]
    <;> ring
  have hcap2 : triCap d.beta 2 =
      kappa - (t + 1 / t) * q + (t - 1 / t) * w := by
    dsimp [triCap, triCoefficient, t, q, w]
    norm_num
    field_simp [hn0, hn1, hn2, hnH]
    ring_nf
    simp only [hH2, hH4]
    <;> ring
  let p : Parameters :=
    { t := t
      q := q
      w := w
      t_pos := ht
      q_ge_one := hq
      relation := hqw
      cap_zero_pos := by rw [← hcap0]; exact ha 0
      cap_left_pos := by rw [← hcap1]; exact ha 1
      cap_right_pos := by rw [← hcap2]; exact ha 2
      cap_left_le := by
        rw [← hcap1]
        have h := d.coefficient_ge_two 1
        change kappa - d.coefficient 1 ≤ kappa - 2
        linarith
      cap_right_le := by
        rw [← hcap2]
        have h := d.coefficient_ge_two 2
        change kappa - d.coefficient 2 ≤ kappa - 2
        linarith }
  have hpa : triCap d.beta 1 = p.a := hcap1
  have hpb : triCap d.beta 2 = p.b := hcap2
  have hlam : boxLambda d.beta = p.lam := by
    dsimp [boxLambda, Parameters.lam]
    rw [show (∑ i, triCap d.beta i) =
        triCap d.beta 0 + triCap d.beta 1 + triCap d.beta 2 by
      simp [Fin.sum_univ_succ]; ring]
    rw [hcap0, hpa, hpb]
  have hgram : triGram d.beta 1 2 = p.c := by
    dsimp [triGram, Parameters.c, p, t, w]
    norm_num [Fin.sum_univ_succ]
    field_simp [hn0, hn1, hn2, hnH]
    ring_nf
    simp only [hH2, hH4]
    <;> ring
  refine ⟨p, rfl, rfl, rfl, hcap0, hpa, hpb, hgram, hlam, ?_⟩
  change (d.beta 0 * triCap d.beta 0 - d.beta 1 * triCap d.beta 1 -
      d.beta 2 * triCap d.beta 2) / H = kappa * (t - 2 * q) + 2 / t
  dsimp [triCap, triCoefficient, t, q]
  norm_num
  field_simp [hn0, hn1, hn2, hnH]
  ring_nf
  simp only [hH2, hH4]
  <;> ring

theorem zero_first_bound (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x) (hx0 : x 0 = 0) : boxValue d.beta x ≤ 1 := by
  obtain ⟨p, _, _, _, _, hpa, hpb, hgram, hlam, _⟩ := normalized_parameters d ha
  have hgram' : triGram d.beta 2 1 = p.c :=
    (DeficitInterior.gram_symm d.beta 2 1).trans hgram
  have hdiag (i : Fin 3) : triGram d.beta i i = 1 := by simp [triGram]
  have hvalue : boxValue d.beta x = p.value (x 1) (x 2) := by
    dsimp [boxValue, Parameters.value]
    simp only [Fin.sum_univ_three, hx0, mul_zero, zero_mul, add_zero, zero_add,
      hdiag, hgram, hgram', hpa, hpb, hlam]
    ring
  rw [hvalue]
  apply rectangle_bound p (x 1) (x 2)
  · exact ⟨(hx 1).1, by simpa [hpa] using (hx 1).2⟩
  · exact ⟨(hx 2).1, by simpa [hpb] using (hx 2).2⟩

theorem lower_face_le_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x) (hz : ∃ i, x i = 0) : boxValue d.beta x ≤ 1 := by
  classical
  obtain ⟨i, hi⟩ := hz
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  let d' := d.reindex e
  let x' := x ∘ e
  have ha' : ∀ j, 0 < triCap d'.beta j := by
    intro j
    change 0 < triCap (d.beta ∘ e) j
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos]
    exact ha _
  have hx' : InDeficitBox d'.beta x' :=
    (DeficitSymmetry.box_perm d.beta x d.beta_pos e).mpr hx
  have hz' : x' 0 = 0 := by
    change x (e 0) = 0
    rw [he]
    exact hi
  have h := zero_first_bound d' ha' x' hx' hz'
  change boxValue (d.beta ∘ e) (x ∘ e) ≤ 1 at h
  rwa [DeficitSymmetry.value_perm d.beta x d.beta_pos] at h

end DeficitLower
end ShieldsKazarinoff
