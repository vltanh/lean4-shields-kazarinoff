import ShieldsKazarinoff.Hlawka
import ShieldsKazarinoff.ShieldsFacetBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Geometric data for the universal nine-quarters inequality

All quantities below are constructed from actual unit vectors and a
balancing relation. The pair certificates are derived by Cauchy–Schwarz.
In particular, neither a cut inequality nor the final distance inequality
is assumed as a geometric input. Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.NineQuarters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pairNorm (u : Fin 4 → E) (a : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ‖a i • u i + a j • u j‖

lemma pairNorm_symm (u : Fin 4 → E) (a : Fin 4 → ℝ) (i j : Fin 4) :
    pairNorm u a i j = pairNorm u a j i := by simp [pairNorm, add_comm]

lemma swapped_norm (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖b • u + a • v‖ = ‖a • u + b • v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    hu, hv, mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

lemma pairNorm_le (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i) (i j : Fin 4) :
    pairNorm u a i j ≤ a i + a j := by
  calc
    _ ≤ ‖a i • u i‖ + ‖a j • u j‖ := norm_add_le _ _
    _ = _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i),
        abs_of_nonneg (ha j), hu, mul_one]

lemma opposite_pair_norms (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hb : (∑ i, a i • u i) = 0) :
    pairNorm u a 0 1 = pairNorm u a 2 3 ∧
    pairNorm u a 0 2 = pairNorm u a 1 3 ∧
    pairNorm u a 0 3 = pairNorm u a 1 2 := by
  have hb' : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 + a 3 • u 3 = 0 := by
    simpa only [Fin.sum_univ_four] using hb
  have h01 : a 0 • u 0 + a 1 • u 1 = -(a 2 • u 2 + a 3 • u 3) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc] using hb'
  have h02 : a 0 • u 0 + a 2 • u 2 = -(a 1 • u 1 + a 3 • u 3) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc, add_comm, add_left_comm] using hb'
  have h03 : a 0 • u 0 + a 3 • u 3 = -(a 1 • u 1 + a 2 • u 2) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc, add_comm, add_left_comm] using hb'
  exact ⟨by simp only [pairNorm, h01, norm_neg],
    by simp only [pairNorm, h02, norm_neg],
    by simp only [pairNorm, h03, norm_neg]⟩

lemma weighted_pair_zero (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < Angular.cosine u v) (hz : a • u + b • v = 0) :
    a = 0 ∧ b = 0 := by
  have hn := norm_add_sq_real (a • u) (b • v)
  simp only [hz, norm_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb, hu, hv, mul_one,
    real_inner_smul_left, real_inner_smul_right] at hn
  have hs := Angular.cosine_sq u v hu hv
  have hscaled := congrArg (fun t : ℝ => a * b * t) hs
  have hidentity : (a - b) ^ 2 + 4 * a * b * Angular.cosine u v ^ 2 = 0 := by
    nlinarith only [hn, hscaled]
  have hp : 0 ≤ 4 * a * b * Angular.cosine u v ^ 2 := by positivity
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (show (a - b) ^ 2 = 0 by nlinarith only [hidentity, hp, sq_nonneg (a - b)]))
  have haz : a = 0 := by
    by_contra hne
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    have hstrict : 0 < 4 * a * b * Angular.cosine u v ^ 2 := by
      rw [← hab]
      positivity
    nlinarith only [hidentity, sq_nonneg (a - b), hstrict]
  exact ⟨haz, hab ▸ haz⟩

private lemma positive_pair_of_balance
    (u v w z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) (hbal : a • u + b • v + c • w + d • z = 0)
    (huv : 0 < Angular.cosine u v) (hwz : 0 < Angular.cosine w z) :
    0 < ‖a • u + b • v‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  obtain ⟨haz, hbz⟩ := weighted_pair_zero u v hu hv a b ha hb huv hzero
  have hother : c • w + d • z = 0 := by simpa [haz, hbz] using hbal
  obtain ⟨hcz, hdz⟩ := weighted_pair_zero w z hw hz c d hc hd hwz hother
  simp [haz, hbz, hcz, hdz] at hs

/-- With no antipodal normal pair, no denominator vanishes, including
when some of the balancing coefficients themselves are zero. -/
lemma three_pair_norms_pos (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j)) :
    0 < pairNorm u a 0 1 ∧ 0 < pairNorm u a 0 2 ∧ 0 < pairNorm u a 0 3 := by
  have hs' : a 0 + a 1 + a 2 + a 3 = 1 := by simpa only [Fin.sum_univ_four] using hs
  have hb' : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 + a 3 • u 3 = 0 := by
    simpa only [Fin.sum_univ_four] using hb
  refine ⟨?_, ?_, ?_⟩
  · exact positive_pair_of_balance (u 0) (u 1) (u 2) (u 3)
      (hu 0) (hu 1) (hu 2) (hu 3) (a 0) (a 1) (a 2) (a 3)
      (ha 0) (ha 1) (ha 2) (ha 3) hs' hb'
      (hcos 0 1 (by decide)) (hcos 2 3 (by decide))
  · exact positive_pair_of_balance (u 0) (u 2) (u 1) (u 3)
      (hu 0) (hu 2) (hu 1) (hu 3) (a 0) (a 2) (a 1) (a 3)
      (ha 0) (ha 2) (ha 1) (ha 3)
      (by simpa only [add_assoc, add_comm, add_left_comm] using hs')
      (by simpa only [add_assoc, add_comm, add_left_comm] using hb')
      (hcos 0 2 (by decide)) (hcos 1 3 (by decide))
  · exact positive_pair_of_balance (u 0) (u 3) (u 1) (u 2)
      (hu 0) (hu 3) (hu 1) (hu 2) (a 0) (a 3) (a 1) (a 2)
      (ha 0) (ha 3) (ha 1) (ha 2)
      (by simpa only [add_assoc, add_comm, add_left_comm] using hs')
      (by simpa only [add_assoc, add_comm, add_left_comm] using hb')
      (hcos 0 3 (by decide)) (hcos 1 2 (by decide))

lemma pairNorm_pos (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j))
    (i j : Fin 4) (hij : i ≠ j) : 0 < pairNorm u a i j := by
  obtain ⟨hx, hy, hz⟩ := three_pair_norms_pos u a hu ha hs hb hcos
  obtain ⟨h01, h02, h03⟩ := opposite_pair_norms u a hb
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hx
  · exact hy
  · exact hz
  · rw [pairNorm_symm]; exact hx
  · exact (hij rfl).elim
  · rw [← h03]; exact hz
  · rw [← h02]; exact hy
  · rw [pairNorm_symm]; exact hy
  · rw [pairNorm_symm, ← h03]; exact hz
  · exact (hij rfl).elim
  · rw [← h01]; exact hx
  · rw [pairNorm_symm]; exact hz
  · rw [pairNorm_symm, ← h02]; exact hy
  · rw [pairNorm_symm, ← h01]; exact hx
  · exact (hij rfl).elim

/-- Original and swapped balancing vectors are genuine dual witnesses. -/
lemma two_pair_certificates (u v z : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b A B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ ⟪u, z⟫_ℝ) (hB : B ≤ ⟪v, z⟫_ℝ)
    (hd : 0 < ‖a • u + b • v‖) :
    max (a * A + b * B) (b * A + a * B) / ‖a • u + b • v‖ ≤ ‖z‖ := by
  apply (div_le_iff₀ hd).mpr
  apply max_le
  · have h1 := mul_le_mul_of_nonneg_left hA ha
    have h2 := mul_le_mul_of_nonneg_left hB hb
    have h3 := real_inner_le_norm (a • u + b • v) z
    simp only [inner_add_left, real_inner_smul_left] at h3
    nlinarith only [h1, h2, h3]
  · have h1 := mul_le_mul_of_nonneg_left hA hb
    have h2 := mul_le_mul_of_nonneg_left hB ha
    have h3 := real_inner_le_norm (b • u + a • v) z
    rw [swapped_norm u v hu hv] at h3
    simp only [inner_add_left, real_inner_smul_left] at h3
    nlinarith only [h1, h2, h3]

lemma ordered_pair_numerator (a b A B : ℝ) (hAB : A ≤ B) :
    max (a * A + b * B) (b * A + a * B) = min a b * A + max a b * B := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, max_eq_left]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hAB)]
  · rw [min_eq_right hba, max_eq_left hba, max_eq_right]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hAB)]

lemma pairSum_permute (f : Fin 4 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    FiniteGeometry.pairSum (fun i j => f (σ i) (σ j)) = FiniteGeometry.pairSum f := by
  unfold FiniteGeometry.pairSum
  have hrow (i : Fin 4) :
      (∑ j, if i ≠ j then f (σ i) (σ j) else 0) =
        ∑ j, if σ i ≠ j then f (σ i) j else 0 := by
    simpa only [σ.injective.ne_iff] using
      (Equiv.sum_comp σ (fun j => if σ i ≠ j then f (σ i) j else 0))
  simp_rw [hrow]
  rw [Equiv.sum_comp σ]

end ShieldsKazarinoff.NineQuarters
