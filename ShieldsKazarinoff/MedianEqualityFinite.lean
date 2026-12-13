import ShieldsKazarinoff.MedianRegular

/-!
# Finite equality lemmas for the median hierarchy

These are elementary equality arguments for finite sums. They will be applied
to equality in the actual closed-face inequality, not assumed as certificates.
Uncompiled source draft; no Lean, Lake, or evaluator has been run.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median

variable {ι : Type*} [DecidableEq ι]

lemma term_eq_of_sum_eq {S : Finset ι} {f g : ι → ℝ}
    (hle : ∀ i ∈ S, f i ≤ g i)
    (heq : (∑ i ∈ S, f i) = ∑ i ∈ S, g i) :
    ∀ i ∈ S, f i = g i := by
  have hz : (∑ i ∈ S, (g i - f i)) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => sub_nonneg.mpr (hle i hi))).mp hz
  intro i hi
  exact (sub_eq_zero.mp (hterm i hi)).symm

lemma exists_subset_pair_card (T : Finset ι) (i j : ι)
    (hi : i ∈ T) (hj : j ∈ T) (m : ℕ) (hm : 2 ≤ m)
    (hmT : m ≤ T.card) :
    ∃ S, S ⊆ T ∧ S.card = m ∧ i ∈ S ∧ j ∈ S := by
  have hpair : ({i, j} : Finset ι) ⊆ T := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hcard : ({i, j} : Finset ι).card ≤ m := by
    by_cases hij : i = j
    · subst j
      simpa using (show 1 ≤ m by omega)
    · simpa [hij] using hm
  obtain ⟨S, hPS, hST, hSm⟩ :=
    Finset.exists_subsuperset_card_eq hpair hcard hmT
  exact ⟨S, hST, hSm, hPS (by simp), hPS (by simp)⟩

/-- Fixed-size subset sums determine every entry when the size is strictly
between zero and the size of the ambient finite set. -/
lemma eq_zero_of_fixed_card_sums (T : Finset ι) (f : ι → ℝ)
    (k : ℕ) (hk : 1 ≤ k) (hkT : k < T.card)
    (hsub : ∀ A, A ⊆ T → A.card = k → (∑ i ∈ A, f i) = 0) :
    ∀ i ∈ T, f i = 0 := by
  have hsame (i j : ι) (hi : i ∈ T) (hj : j ∈ T) : f i = f j := by
    by_cases hij : i = j
    · simpa only [hij]
    have hj' : j ∈ T.erase i := by simp [hi, hj, hij.symm]
    have hcard : ((T.erase i).erase j).card = T.card - 2 := by
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
      omega
    have hkcard : k - 1 ≤ ((T.erase i).erase j).card := by rw [hcard]; omega
    obtain ⟨B, hBT, hBk⟩ := Finset.exists_subset_card_eq hkcard
    have hBi : i ∉ B := by
      intro h
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hBT h)).2).1 rfl
    have hBj : j ∉ B := by
      intro h
      exact (Finset.mem_erase.mp (hBT h)).1 rfl
    have hBT' : B ⊆ T := by
      intro x hx
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hBT hx)).2).2
    have hAi : (insert i B).card = k := by rw [Finset.card_insert_of_notMem hBi, hBk]; omega
    have hAj : (insert j B).card = k := by rw [Finset.card_insert_of_notMem hBj, hBk]; omega
    have hsi := hsub (insert i B) (Finset.insert_subset hi hBT') hAi
    have hsj := hsub (insert j B) (Finset.insert_subset hj hBT') hAj
    rw [Finset.sum_insert hBi] at hsi
    rw [Finset.sum_insert hBj] at hsj
    linarith
  obtain ⟨A, hAT, hAk⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hkT)
  intro i hi
  have hs := hsub A hAT hAk
  have hconst : (∑ j ∈ A, f j) = (k : ℝ) * f i := by
    calc
      _ = ∑ _j ∈ A, f i := Finset.sum_congr rfl (fun j hj => hsame j i (hAT hj) hi)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hAk]
  rw [hconst] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (show k ≠ 0 by omega))

/-- Equality of the first moment with the quadratic upper bound forces zero
variance. This is the only Cauchy equality argument needed below. -/
lemma constant_of_first_second_moments (S : Finset ι) (a : ι → ℝ) (t : ℝ)
    (hfirst : (∑ i ∈ S, a i) = (S.card : ℝ) * t)
    (hsecond : (∑ i ∈ S, (a i) ^ 2) ≤ (S.card : ℝ) * t ^ 2) :
    ∀ i ∈ S, a i = t := by
  have hid : (∑ i ∈ S, (a i - t) ^ 2) =
      (∑ i ∈ S, (a i) ^ 2) - (2 * t) * (∑ i ∈ S, a i) +
        (S.card : ℝ) * t ^ 2 := by
    calc
      _ = ∑ i ∈ S, ((a i) ^ 2 - (2 * t) * a i + t ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul]
  have hz : (∑ i ∈ S, (a i - t) ^ 2) = 0 := by
    apply le_antisymm
    · rw [hid, hfirst]
      nlinarith only [hsecond]
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ S) =>
    sq_nonneg (a i - t))).mp hz
  intro i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hterm i hi))

/-- The equality case of the arithmetic-harmonic mean inequality, proved by
the sum of the pairwise nonnegative squared differences. -/
lemma radii_eq_of_inverse_mean_equality (S : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 < r i)
    (heq : (∑ i ∈ S, r i) * (∑ i ∈ S, (r i)⁻¹) = (S.card : ℝ) ^ 2) :
    ∀ i ∈ S, ∀ j ∈ S, r i = r j := by
  let q : ι → ι → ℝ := fun i j => (r i - r j) ^ 2 / (r i * r j)
  have hq (i j : ι) (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ q i j :=
    div_nonneg (sq_nonneg _) (mul_pos (hr i hi) (hr j hj)).le
  have hqform (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      q i j = r i * (r j)⁻¹ + r j * (r i)⁻¹ - 2 := by
    dsimp [q]
    field_simp [ne_of_gt (hr i hi), ne_of_gt (hr j hj)]
    ring
  have hinner (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, q i j) =
        r i * (∑ j ∈ S, (r j)⁻¹) + (∑ j ∈ S, r j) * (r i)⁻¹ -
          (S.card : ℝ) * 2 := by
    rw [Finset.sum_congr rfl (fun j hj => hqform i j hi hj)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hid : (∑ i ∈ S, ∑ j ∈ S, q i j) =
      2 * ((∑ i ∈ S, r i) * (∑ j ∈ S, (r j)⁻¹) - (S.card : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hz : (∑ i ∈ S, ∑ j ∈ S, q i j) = 0 := by rw [hid, heq]; ring
  have hiZero := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
    Finset.sum_nonneg (fun j hj => hq i j hi hj))).mp hz
  intro i hi j hj
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hq i j hi hj)).mp
    (hiZero i hi) j hj
  have hsq : (r i - r j) ^ 2 = 0 := by
    have hm : (r i - r j) ^ 2 * (r i * r j)⁻¹ = 0 := by
      simpa only [q, div_eq_mul_inv] using hzero
    exact (mul_eq_zero.mp hm).resolve_right
      (inv_ne_zero (mul_ne_zero (ne_of_gt (hr i hi)) (ne_of_gt (hr j hj))))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end ShieldsKazarinoff.Median
