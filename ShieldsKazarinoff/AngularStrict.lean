import ShieldsKazarinoff.Angular
import ShieldsKazarinoff.FinitePairs

/-!
# Strict angular inequality with zero weights

The positive-weight result extends by a direct three-variable square
completion when one coefficient vanishes. No Perron--Frobenius theorem,
spectral computation, or limiting strictness argument is needed.
Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Angular

lemma triple_kernel_lt (x y z a b c : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : a < 1) (hb : b < 1) (hc : c < 1)
    (hs : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    x * y * a + x * z * b + y * z * c < x ^ 2 + y ^ 2 + z ^ 2 := by
  have hxy := mul_le_mul_of_nonneg_left ha.le (mul_nonneg hx hy)
  have hxz := mul_le_mul_of_nonneg_left hb.le (mul_nonneg hx hz)
  have hyz := mul_le_mul_of_nonneg_left hc.le (mul_nonneg hy hz)
  by_cases hsame : x = y ∧ y = z
  · have hxz' : x = z := hsame.1.trans hsame.2
    have hyz' : y = z := hsame.2
    have hzpos : 0 < z := by rw [hxz', hyz'] at hs; nlinarith
    have hstrict := mul_lt_mul_of_pos_left ha (mul_pos hzpos hzpos)
    rw [hxz', hyz'] at hxy hxz hyz ⊢
    nlinarith
  · have hdiff : 0 < (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 := by
      by_cases hxy' : x = y
      · have hyz' : y ≠ z := fun hh => hsame ⟨hxy', hh⟩
        have hp : 0 < (y - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hyz')
        nlinarith [sq_nonneg (x - y), sq_nonneg (x - z)]
      · have hp : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy')
        nlinarith [sq_nonneg (y - z), sq_nonneg (x - z)]
    nlinarith

lemma tetra_energy_lt_of_zero_weight (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (hd : Pairwise (fun i j => u i ≠ u j)) (x : Fin 4 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i)
    (k : Fin 4) (hk : x k = 0) : energy u x < ∑ i, x i ^ 2 := by
  have hsum : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := hxpos
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mpr
      ⟨i, mem_univ i, sq_pos_of_pos hi⟩
  have hc (i j : Fin 4) (hij : i ≠ j) : cosine (u i) (u j) < 1 :=
    cosine_lt_one _ _ (hu i) (hu j) (hd hij)
  have he : energy u x =
      x 0 * x 1 * cosine (u 0) (u 1) +
      x 0 * x 2 * cosine (u 0) (u 2) +
      x 0 * x 3 * cosine (u 0) (u 3) +
      x 1 * x 2 * cosine (u 1) (u 2) +
      x 1 * x 3 * cosine (u 1) (u 3) +
      x 2 * x 3 * cosine (u 2) (u 3) :=
    FiniteGeometry.pairSum_fin_four _ (fun i j => by rw [cosine_symm]; ring)
  rw [he, Fin.sum_univ_four]
  fin_cases k
  · have hs : 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simpa only [Fin.sum_univ_four, hk, zero_pow (by decide : 2 ≠ 0), zero_add] using hsum
    simpa only [hk, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0)] using
      triple_kernel_lt (x 1) (x 2) (x 3) _ _ _ (hx 1) (hx 2) (hx 3)
        (hc 1 2 (by decide)) (hc 1 3 (by decide)) (hc 2 3 (by decide)) hs
  · have hs : 0 < x 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simpa only [Fin.sum_univ_four, hk, zero_pow (by decide : 2 ≠ 0), add_zero] using hsum
    simpa only [hk, zero_mul, mul_zero, zero_add, add_zero,
      zero_pow (by decide : 2 ≠ 0)] using
      triple_kernel_lt (x 0) (x 2) (x 3) _ _ _ (hx 0) (hx 2) (hx 3)
        (hc 0 2 (by decide)) (hc 0 3 (by decide)) (hc 2 3 (by decide)) hs
  · have hs : 0 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
      simpa only [Fin.sum_univ_four, hk, zero_pow (by decide : 2 ≠ 0), add_zero] using hsum
    simpa only [hk, zero_mul, mul_zero, zero_add, add_zero,
      zero_pow (by decide : 2 ≠ 0)] using
      triple_kernel_lt (x 0) (x 1) (x 3) _ _ _ (hx 0) (hx 1) (hx 3)
        (hc 0 1 (by decide)) (hc 0 3 (by decide)) (hc 1 3 (by decide)) hs
  · have hs : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa only [Fin.sum_univ_four, hk, zero_pow (by decide : 2 ≠ 0), add_zero] using hsum
    simpa only [hk, zero_mul, mul_zero, zero_add, add_zero,
      zero_pow (by decide : 2 ≠ 0)] using
      triple_kernel_lt (x 0) (x 1) (x 2) _ _ _ (hx 0) (hx 1) (hx 2)
        (hc 0 1 (by decide)) (hc 0 2 (by decide)) (hc 1 2 (by decide)) hs

/-- Nonnegative, nonzero weights suffice for strictness. -/
theorem tetra_energy_lt (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hd : Pairwise (fun i j => u i ≠ u j)) (hxpos : ∃ i, 0 < x i) :
    energy u x < ∑ i, x i ^ 2 := by
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨k, hk⟩ := hz
    exact tetra_energy_lt_of_zero_weight u hu hd x hx hxpos k hk
  · have hp : ∀ i, 0 < x i := by
      intro i
      exact lt_of_le_of_ne (hx i) (Ne.symm (fun hi => hz ⟨i, hi⟩))
    exact tetra_energy_lt_pos u hu he x hp hd

end ShieldsKazarinoff.Angular
