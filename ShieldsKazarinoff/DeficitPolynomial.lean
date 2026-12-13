module

public import ShieldsKazarinoff.DeficitScalar

/-!
# The degree-ten lower-face comparison polynomial

The variable in this file is `r = t - 1`; the proof treats the entire interval
`[0, 5/16]` at once.  The second derivative is negative by two paired monomial
estimates.  Concavity then reduces positivity to the two exact endpoints.
-/

@[expose] public section

noncomputable section
open Set Finset Polynomial
open scoped BigOperators

namespace ShieldsKazarinoff
namespace DeficitPolynomial

def P : Polynomial ℝ :=
  C (16 * Real.sqrt 2 - 8) * X ^ 10 +
  C (232 * Real.sqrt 2 - 369) * X ^ 9 +
  C (2344 * Real.sqrt 2 - 3329) * X ^ 8 +
  C (12664 * Real.sqrt 2 - 17880) * X ^ 7 +
  C (44328 * Real.sqrt 2 - 62736) * X ^ 6 +
  C (108688 * Real.sqrt 2 - 153762) * X ^ 5 +
  C (188472 * Real.sqrt 2 - 266546) * X ^ 4 +
  C (224192 * Real.sqrt 2 - 317056) * X ^ 3 +
  C (172352 * Real.sqrt 2 - 243744) * X ^ 2 +
  C (76728 * Real.sqrt 2 - 108509) * X +
  C (15000 * Real.sqrt 2 - 21213)

def second (r : ℝ) : ℝ :=
  (1440 * Real.sqrt 2 - 720) * r ^ 8 +
  (16704 * Real.sqrt 2 - 26568) * r ^ 7 +
  (131264 * Real.sqrt 2 - 186424) * r ^ 6 +
  (531888 * Real.sqrt 2 - 750960) * r ^ 5 +
  (1329840 * Real.sqrt 2 - 1882080) * r ^ 4 +
  (2173760 * Real.sqrt 2 - 3075240) * r ^ 3 +
  (2261664 * Real.sqrt 2 - 3198552) * r ^ 2 +
  (1345152 * Real.sqrt 2 - 1902336) * r +
  (344704 * Real.sqrt 2 - 487488)

def gamma (r : ℝ) : ℝ :=
  1440 * r ^ 8 + 16704 * r ^ 7 + 131264 * r ^ 6 + 531888 * r ^ 5 +
  1329840 * r ^ 4 + 2173760 * r ^ 3 + 2261664 * r ^ 2 +
  1345152 * r + 344704

def upper (r : ℝ) : ℝ :=
  -896 - 384 * r - 29088 * r ^ 2 - 438400 * r ^ 3 - 570960 * r ^ 4 +
  507696 * r ^ 5 - 321664 * r ^ 6 - 1201536 * r ^ 7 + 537120 * r ^ 8

lemma second_eq (r : ℝ) : P.derivative.derivative.eval r = second r := by
  norm_num [P, second, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_add]
  <;> ring

lemma upper_gap (r : ℝ) :
    upper r - 408 * second r = (577 - 408 * Real.sqrt 2) * gamma r := by
  dsimp [upper, second, gamma]
  ring

lemma second_lt_upper (r : ℝ) (hr : 0 ≤ r) :
    408 * second r < upper r := by
  have hg : 0 < gamma r := by dsimp [gamma]; positivity
  have hs : 0 < 577 - 408 * Real.sqrt 2 := by
    nlinarith [sqrt_two_lt_577_408]
  have hp := mul_pos hs hg
  nlinarith only [hp, upper_gap r]

lemma upper_le_neg (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ (5 : ℝ) / 16) :
    upper r ≤ -896 := by
  have h45 : -570960 * r ^ 4 + 507696 * r ^ 5 ≤ -412305 * r ^ 4 := by
    have h := mul_nonneg (sub_nonneg.mpr hr') (pow_nonneg hr 4)
    nlinarith only [h]
  have h78 : -1201536 * r ^ 7 + 537120 * r ^ 8 ≤ -1033686 * r ^ 7 := by
    have h := mul_nonneg (sub_nonneg.mpr hr') (pow_nonneg hr 7)
    nlinarith only [h]
  dsimp [upper]
  nlinarith only [h45, h78, hr, pow_nonneg hr 2, pow_nonneg hr 3,
    pow_nonneg hr 4, pow_nonneg hr 6, pow_nonneg hr 7]

theorem second_negative (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (5 / 16)) :
    P.derivative.derivative.eval r < 0 := by
  rw [second_eq]
  have h₁ := second_lt_upper r hr.1
  have h₂ := upper_le_neg r hr.1 hr.2
  linarith

theorem concave : ConcaveOn ℝ (Icc (0 : ℝ) (5 / 16)) (fun r => P.eval r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun r => P.derivative.eval r)
    (f'' := fun r => P.derivative.derivative.eval r)
    (convex_Icc 0 (5 / 16)) P.continuous.continuousOn
  · intro r _
    exact (P.hasDerivAt r).hasDerivWithinAt
  · intro r _
    exact (P.derivative.hasDerivAt r).hasDerivWithinAt
  · intro r hr
    exact le_of_lt (second_negative r (interior_subset hr))

lemma eval_zero : P.eval 0 = 15000 * Real.sqrt 2 - 21213 := by
  simp [P]

lemma eval_right : P.eval ((5 : ℝ) / 16) =
    (-12598360981597251 + 8908388991369730 * Real.sqrt 2) / 137438953472 := by
  norm_num [P]
  <;> ring

lemma zero_positive : 0 < P.eval 0 := by
  rw [eval_zero]
  nlinarith [sqrt_two_gt_1393_985]

lemma right_positive : 0 < P.eval ((5 : ℝ) / 16) := by
  rw [eval_right]
  nlinarith [sqrt_two_gt_1393_985]

theorem positive (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (5 / 16)) :
    0 < P.eval r := by
  by_cases hz : r = 0
  · simpa [hz] using zero_positive
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  have ha : 0 ≤ 1 - 16 * r / 5 := by linarith [hr.2]
  have hb : 0 < 16 * r / 5 := by positivity
  have hconc := concave
  rw [ConcaveOn] at hconc
  have hleft : (0 : ℝ) ∈ Icc (0 : ℝ) (5 / 16) := by constructor <;> norm_num
  have hright : (5 / 16 : ℝ) ∈ Icc (0 : ℝ) (5 / 16) := by constructor <;> norm_num
  have hc := hconc.2 hleft hright ha hb.le (by ring)
  have harg : (1 - 16 * r / 5) * 0 + (16 * r / 5) * (5 / 16) = r := by ring
  simp only [smul_eq_mul, harg] at hc
  have hpos : 0 < (1 - 16 * r / 5) * P.eval 0 +
      (16 * r / 5) * P.eval (5 / 16) :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha (le_of_lt zero_positive))
      (mul_pos hb right_positive)
  exact lt_of_lt_of_le hpos hc

def symmetricCap (t : ℝ) : ℝ := kappa - t - 1 / t
def symmetricLambda (t : ℝ) : ℝ := 6 - Real.sqrt 2 - Real.sqrt 2 * (t + 1 / t)
def symmetricCross (t : ℝ) : ℝ := t ^ 2 / 2 - 1
def comparisonA : ℝ := kappa - 2
def comparisonB (t : ℝ) : ℝ := 2 * symmetricCap t - comparisonA

def comparisonNumerator (t : ℝ) : ℝ :=
  symmetricLambda t ^ 2 *
    ((symmetricLambda t - 1) * (comparisonA ^ 2 + comparisonB t ^ 2) +
      2 * symmetricCross t * comparisonA * comparisonB t)

def comparisonDeterminant (t : ℝ) : ℝ :=
  (symmetricLambda t - 1) ^ 2 - symmetricCross t ^ 2

lemma polynomial_identity (t : ℝ) (ht : t ≠ 0) :
    P.eval (t - 1) = t ^ 5 *
      (4 * comparisonDeterminant t - comparisonNumerator t) := by
  have hs₃ : (Real.sqrt (2 : ℝ)) ^ 3 = 2 * Real.sqrt 2 := by
    calc
      _ = Real.sqrt 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = _ := by rw [sqrt_two_sq]; ring
  have hs₄ : (Real.sqrt (2 : ℝ)) ^ 4 = 4 := by
    calc
      _ = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = _ := by rw [sqrt_two_sq]; norm_num
  have hs₅ : (Real.sqrt (2 : ℝ)) ^ 5 = 4 * Real.sqrt 2 := by
    calc
      _ = Real.sqrt 2 * (Real.sqrt 2) ^ 4 := by ring
      _ = _ := by rw [hs₄]; ring
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, comparisonDeterminant,
    comparisonNumerator, symmetricLambda, symmetricCross, comparisonA,
    comparisonB, symmetricCap, kappa]
  field_simp [ht]
  ring_nf
  simp only [sqrt_two_sq, hs₃, hs₄, hs₅]
  <;> ring

/-- Exact positivity of the cleared denominator comparison on the full
interval.  This is the difficult polynomial step in the lower-face proof. -/
theorem comparison_gap_positive (t : ℝ)
    (ht : t ∈ Icc (1 : ℝ) (21 / 16)) :
    0 < 4 * comparisonDeterminant t - comparisonNumerator t := by
  have htpos : 0 < t := by linarith [ht.1]
  have hp := positive (t - 1) (by constructor <;> linarith [ht.1, ht.2])
  rw [polynomial_identity t (ne_of_gt htpos)] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos htpos 5)).mp hp

theorem comparison_quotient_lt_one (t : ℝ)
    (ht : t ∈ Icc (1 : ℝ) (21 / 16))
    (hD : 0 < comparisonDeterminant t) :
    comparisonNumerator t / (4 * comparisonDeterminant t) < 1 := by
  apply (div_lt_iff₀ (by positivity : 0 < 4 * comparisonDeterminant t)).2
  linarith [comparison_gap_positive t ht]

end DeficitPolynomial
end ShieldsKazarinoff
