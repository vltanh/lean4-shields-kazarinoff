import ShieldsKazarinoff.FiniteGeometry

/-!
# Geometric medians and balanced unit-ball directions

The certificate is derived from an actual minimizer of the sum of distances.
At a vertex, the missing unit directions are supplied from the unit ball.
The proof uses a one-sided directional derivative, so it does not assume a
subgradient theorem or differentiability at a zero vertex.

Uncompiled source draft; no Lean compiler or build has been run.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff
namespace Median

open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def IsGeometricMedian (V : ι → E) (P : E) : Prop :=
  ∀ Q : E, radiusSum V P ≤ radiusSum V Q

/-- Only geometric data are stored. The face-distance hierarchy is not a field. -/
structure BalancedDirections (V : ι → E) (P : E) where
  direction : ι → E
  norm_le : ∀ i, ‖direction i‖ ≤ 1
  balance : (∑ i, direction i) = 0
  radial : ∀ i, ‖V i - P‖ • direction i = V i - P

def BalancedDirections.atZero {V : ι → E} {P : E} (d : BalancedDirections V P) :
    BalancedDirections (translate V P) 0 where
  direction := d.direction
  norm_le := d.norm_le
  balance := d.balance
  radial i := by simpa [translate] using d.radial i

def normalizedDirection (X : E) : E := ‖X‖⁻¹ • X

lemma normalizedDirection_zero : normalizedDirection (0 : E) = 0 := by
  simp [normalizedDirection]

lemma norm_normalizedDirection {X : E} (hX : X ≠ 0) :
    ‖normalizedDirection X‖ = 1 := by
  rw [normalizedDirection, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hX))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)

lemma norm_normalizedDirection_le (X : E) : ‖normalizedDirection X‖ ≤ 1 := by
  by_cases hX : X = 0
  · simp [hX, normalizedDirection_zero]
  · exact (norm_normalizedDirection hX).le

lemma norm_smul_normalizedDirection (X : E) :
    ‖X‖ • normalizedDirection X = X := by
  by_cases hX : X = 0
  · simp [hX]
  · rw [normalizedDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX), one_smul]

lemma BalancedDirections.unit_of_ne {V : ι → E} {P : E}
    (d : BalancedDirections V P) {i : ι} (hi : V i ≠ P) :
    ‖d.direction i‖ = 1 := by
  have hr : 0 < ‖V i - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hi)
  have h := congrArg norm (d.radial i)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] at h
  exact (mul_left_cancel₀ (ne_of_gt hr)) (by simpa using h)

lemma BalancedDirections.inner_radial {V : ι → E} {P : E}
    (d : BalancedDirections V P) (i : ι) :
    ⟪d.direction i, V i - P⟫_ℝ = ‖V i - P‖ := by
  by_cases hi : V i = P
  · simp [hi]
  · calc
      _ = ⟪d.direction i, ‖V i - P‖ • d.direction i⟫_ℝ :=
        congrArg (fun X => ⟪d.direction i, X⟫_ℝ) (d.radial i).symm
      _ = _ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, d.unit_of_ne hi]
        ring

/-- The balanced-direction condition is sufficient for a global minimum. -/
theorem BalancedDirections.isGeometricMedian {V : ι → E} {P : E}
    (d : BalancedDirections V P) : IsGeometricMedian V P := by
  intro Q
  have hpoint (i : ι) : ‖V i - P‖ - ⟪d.direction i, Q - P⟫_ℝ ≤ ‖V i - Q‖ := by
    have hCS := real_inner_le_norm (d.direction i) (V i - Q)
    have hnorm := mul_le_mul_of_nonneg_right (d.norm_le i) (norm_nonneg (V i - Q))
    have hid : V i - Q = (V i - P) - (Q - P) := by abel
    rw [hid, inner_sub_right, d.inner_radial] at hCS
    simpa only [one_mul] using hCS.trans hnorm
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hpoint i)
  rw [Finset.sum_sub_distrib, ← sum_inner, d.balance, inner_zero_left, sub_zero] at hsum
  simpa [radiusSum, dist_eq_norm, norm_sub_rev] using hsum

lemma norm_sub_line_hasDerivAt (X U : E) (hX : X ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖X - t • U‖)
      (-⟪normalizedDirection X, U⟫_ℝ) 0 := by
  have hv : HasDerivAt (fun t : ℝ => X - t • U) (-U) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) X).sub
      ((hasDerivAt_id (0 : ℝ)).smul_const U)
  have hsq := hv.norm_sq
  have hs := hsq.sqrt (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hX))
  have heq : (fun t : ℝ => Real.sqrt (‖X - t • U‖ ^ 2)) =
      (fun t : ℝ => ‖X - t • U‖) := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hs
  apply hs.congr_deriv
  simp only [zero_smul, sub_zero, Real.sqrt_sq (norm_nonneg X), inner_neg_right,
    normalizedDirection, real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hX]
  ring

lemma right_derivative_nonneg {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hmin : ∀ t : ℝ, 0 ≤ t → f 0 ≤ f t) : 0 ≤ a := by
  apply le_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr (hmin t ht'.le))

/-- The sum of normalized nonzero directions has norm at most the number
of vertices coinciding with the median. -/
lemma median_direction_sum_bound (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) :
    ‖∑ i, normalizedDirection (V i - P)‖ ≤
      ((Finset.univ.filter (fun i => V i = P)).card : ℝ) := by
  classical
  let S : E := ∑ i, normalizedDirection (V i - P)
  let Z : Finset ι := Finset.univ.filter (fun i => V i = P)
  let g : ℝ → ℝ := fun t => ∑ i,
    if V i = P then t * ‖S‖ else ‖(V i - P) - t • S‖
  have hzero : g 0 = radiusSum V P := by
    dsimp [g, radiusSum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : V i = P <;> simp [hi, dist_eq_norm, norm_sub_rev]
  have hpositive (t : ℝ) (ht : 0 ≤ t) : g t = radiusSum V (P + t • S) := by
    dsimp [g, radiusSum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : V i = P
    · simp [hi, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht]
    · rw [if_neg hi, dist_eq_norm, norm_sub_rev]
      congr 1
      abel
  have hgmin : ∀ t : ℝ, 0 ≤ t → g 0 ≤ g t := by
    intro t ht
    rw [hzero, hpositive t ht]
    exact hP (P + t • S)
  have hd (i : ι) : HasDerivAt
      (fun t : ℝ => if V i = P then t * ‖S‖ else ‖(V i - P) - t • S‖)
      (if V i = P then ‖S‖ else -⟪normalizedDirection (V i - P), S⟫_ℝ) 0 := by
    by_cases hi : V i = P
    · simpa [hi] using (hasDerivAt_id (0 : ℝ)).mul_const ‖S‖
    · simpa [hi] using norm_sub_line_hasDerivAt (V i - P) S (sub_ne_zero.mpr hi)
  have hg := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) (fun i _ => hd i)
  have hderiv : (∑ i, if V i = P then ‖S‖ else
      -⟪normalizedDirection (V i - P), S⟫_ℝ) = (Z.card : ℝ) * ‖S‖ - ‖S‖ ^ 2 := by
    have hterm (i : ι) : (if V i = P then ‖S‖ else
        -⟪normalizedDirection (V i - P), S⟫_ℝ) =
        (if V i = P then ‖S‖ else 0) - ⟪normalizedDirection (V i - P), S⟫_ℝ := by
      by_cases hi : V i = P <;> simp [hi, normalizedDirection_zero]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← sum_inner]
    have hcount : (∑ i, if V i = P then ‖S‖ else 0) = (Z.card : ℝ) * ‖S‖ := by
      rw [← Finset.sum_filter]
      simp [Z]
    rw [hcount]
    change (Z.card : ℝ) * ‖S‖ - ⟪S, S⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
  have hnonneg := right_derivative_nonneg hg hgmin
  rw [hderiv] at hnonneg
  by_cases hS : ‖S‖ = 0
  · change ‖S‖ ≤ (Z.card : ℝ)
    rw [hS]
    exact Nat.cast_nonneg Z.card
  · have hSpos := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
    have h := nonneg_of_mul_nonneg_left
      (show 0 ≤ ‖S‖ * ((Z.card : ℝ) - ‖S‖) by nlinarith only [hnonneg]) hSpos
    change ‖S‖ ≤ (Z.card : ℝ)
    linarith

/-- Construct the unit-ball subgradients from the actual minimum. -/
theorem balancedDirections_of_median (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) : Nonempty (BalancedDirections V P) := by
  classical
  let Z : Finset ι := Finset.univ.filter (fun i => V i = P)
  let z : ℝ := Z.card
  let S : E := ∑ i, normalizedDirection (V i - P)
  have hb : ‖S‖ ≤ z := median_direction_sum_bound V P hP
  by_cases hz : Z.card = 0
  · have hS : S = 0 := norm_eq_zero.mp (le_antisymm (by simpa [z, hz] using hb) (norm_nonneg _))
    refine ⟨{ direction := fun i => normalizedDirection (V i - P)
      norm_le := fun i => norm_normalizedDirection_le _
      balance := hS
      radial := fun i => norm_smul_normalizedDirection _ }⟩
  · have hzpos : 0 < z := by exact_mod_cast Nat.pos_of_ne_zero hz
    let u : ι → E := fun i => if V i = P then -(z⁻¹ • S)
      else normalizedDirection (V i - P)
    have hu (i : ι) : ‖u i‖ ≤ 1 := by
      by_cases hi : V i = P
      · rw [u, if_pos hi, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hzpos)]
        calc
          z⁻¹ * ‖S‖ ≤ z⁻¹ * z := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hzpos).le
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hzpos)
      · simpa [u, hi] using norm_normalizedDirection_le (V i - P)
    have hbal : (∑ i, u i) = 0 := by
      have hterm (i : ι) : u i = normalizedDirection (V i - P) +
          (if V i = P then -(z⁻¹ • S) else 0) := by
        by_cases hi : V i = P <;> simp [u, hi, normalizedDirection_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      change S + (Z.card : ℝ) • -(z⁻¹ • S) = 0
      change S + z • -(z⁻¹ • S) = 0
      simp [smul_neg, smul_smul, ne_of_gt hzpos]
    refine ⟨{ direction := u, norm_le := hu, balance := hbal, radial := ?_ }⟩
    intro i
    by_cases hi : V i = P
    · simp [hi]
    · simpa [u, hi] using norm_smul_normalizedDirection (V i - P)

theorem isGeometricMedian_iff_balancedDirections (V : ι → E) (P : E) :
    IsGeometricMedian V P ↔ Nonempty (BalancedDirections V P) := by
  constructor
  · exact balancedDirections_of_median V P
  · rintro ⟨d⟩
    exact d.isGeometricMedian

end Median
end ShieldsKazarinoff
