import ShieldsKazarinoff.NineQuartersStrictCuts
import ShieldsKazarinoff.NineQuartersZeroWeight

/-!
# Strict nine-quarters for every feasible enclosing normal configuration

The statement concerns actual feasible vectors for the six pairs.  It does
not assume affine independence, positive balancing weights, distinct normal
directions, positive heights, or a positive angle between two normals.

Repeated directions can have their balancing weights merged.  An antipodal
pair has its own two-point balancing relation.  Both cases therefore reduce
to the zero-weight theorem.  The remaining case has positive weights,
distinct directions, and positive pair denominators, so the rescaled cut
theorem applies.

Uncompiled Lean source draft; no kernel check has been performed.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.NineQuarters
open FiniteGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Merging the weights of equal directions preserves a normalized balance
and makes one weight zero.  This is a construction, not an extra assumption
on the normal configuration. -/
lemma balance_with_zero_of_repeated
    (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hs : (∑ k, a k) = 1)
    (hb : (∑ k, a k • u k) = 0)
    (i j : Fin 4) (hij : i ≠ j) (heq : u i = u j) :
    ∃ b : Fin 4 → ℝ, (∀ k, 0 ≤ b k) ∧ (∑ k, b k) = 1 ∧
      (∑ k, b k • u k) = 0 ∧ (∃ k, b k = 0) := by
  classical
  let b : Fin 4 → ℝ := fun k =>
    a k + (if k = i then a j else 0) - (if k = j then a j else 0)
  have hnonneg : ∀ k, 0 ≤ b k := by
    intro k
    by_cases hki : k = i
    · subst k
      simpa [b, hij] using add_nonneg (ha i) (ha j)
    · by_cases hkj : k = j
      · subst k
        simp [b, Ne.symm hij]
      · simpa [b, hki, hkj] using ha k
  have hsum : (∑ k, b k) = 1 := by
    simp [b, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
  have hterm (k : Fin 4) :
      b k • u k = a k • u k +
        (if k = i then a j • u i else 0) -
        (if k = j then a j • u j else 0) := by
    by_cases hki : k = i
    · subst k
      simp [b, hij, add_smul]
    · by_cases hkj : k = j
      · subst k
        simp [b, Ne.symm hij]
      · simp [b, hki, hkj]
  have hbalance : (∑ k, b k • u k) = 0 := by
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hb, heq]
  exact ⟨b, hnonneg, hsum, hbalance, j, by simp [b, Ne.symm hij]⟩

/-- An antipodal pair supplies a normalized balance supported on those two
indices.  Since there are four indices, at least one weight is zero. -/
lemma balance_with_zero_of_antipodal
    (u : Fin 4 → E) (i j : Fin 4) (hij : i ≠ j)
    (hanti : u i + u j = 0) :
    ∃ b : Fin 4 → ℝ, (∀ k, 0 ≤ b k) ∧ (∑ k, b k) = 1 ∧
      (∑ k, b k • u k) = 0 ∧ (∃ k, b k = 0) := by
  classical
  let b : Fin 4 → ℝ := fun k =>
    (if k = i then (1 / 2 : ℝ) else 0) +
      (if k = j then (1 / 2 : ℝ) else 0)
  have hnonneg : ∀ k, 0 ≤ b k := by
    intro k
    dsimp [b]
    positivity
  have hsum : (∑ k, b k) = 1 := by
    norm_num [b, Finset.sum_add_distrib]
  have hbalance : (∑ k, b k • u k) = 0 := by
    simp only [b, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← smul_add, hanti, smul_zero]
  have hother : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hki, hkj⟩ := hother
  exact ⟨b, hnonneg, hsum, hbalance, k, by simp [b, hki, hkj]⟩

/-- Every feasible enclosing unit quadruple has a strict nine-quarters
bound.  Zero heights, zero weights, repeated directions, antipodal pairs,
and lower-dimensional configurations are all included. -/
theorem pairSum_gt_nine_quarters
    (u : Fin 4 → E) (a h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : (∑ i, a i) = 1)
    (hb : (∑ i, a i • u i) = 0)
    (hh : ∀ i, 0 ≤ h i) (hhpos : 0 < ∑ i, h i)
    (hq : ∀ i j, 0 ≤ q i j)
    (hqsymm : ∀ i j, q i j = q j i)
    (hfeas : ∀ i j, i ≠ j → ∃ z : E,
      ‖z‖ = q i j ∧ h i ≤ ⟪u i, z⟫_ℝ ∧ h j ≤ ⟪u j, z⟫_ℝ) :
    (9 / 4 : ℝ) * (∑ i, h i) < pairSum q := by
  classical
  by_cases hzero : ∃ i, a i = 0
  · exact pairSum_gt_nine_quarters_of_zero_weight u a h q
      hu ha hs hb hh hhpos hq hqsymm hfeas hzero
  have hpos : ∀ i, 0 < a i := by
    intro i
    exact lt_of_le_of_ne (ha i) (Ne.symm (fun hi => hzero ⟨i, hi⟩))
  by_cases hinj : Function.Injective u
  · by_cases hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j)
    · have hstrict := normal_bound_strict u a h hu hpos hs hb hcos hinj hh hhpos
      apply hstrict.trans_le
      apply pairSum_mono
      intro i j hij
      obtain ⟨z, hz, hi, hj⟩ := hfeas i j hij
      have hd := pairNorm_pos u a hu ha hs hb hcos i j hij
      have hpair := two_pair_certificates (u i) (u j) z
        (hu i) (hu j) (a i) (a j) (h i) (h j) (ha i) (ha j) hi hj hd
      simpa only [pairLower, pairNorm, hz] using hpair
    · push_neg at hcos
      obtain ⟨i, j, hij, hcos⟩ := hcos
      have hnorm : ‖u i + u j‖ = 0 := by
        have hc := Angular.cosine_eq_half_norm (u i) (u j) (hu i) (hu j)
        have hn := norm_nonneg (u i + u j)
        linarith
      obtain ⟨b, hbn, hbs, hbb, hbz⟩ :=
        balance_with_zero_of_antipodal u i j hij (norm_eq_zero.mp hnorm)
      exact pairSum_gt_nine_quarters_of_zero_weight u b h q
        hu hbn hbs hbb hh hhpos hq hqsymm hfeas hbz
  · unfold Function.Injective at hinj
    push_neg at hinj
    obtain ⟨i, j, heq, hij⟩ := hinj
    obtain ⟨b, hbn, hbs, hbb, hbz⟩ :=
      balance_with_zero_of_repeated u a ha hs hb i j hij heq
    exact pairSum_gt_nine_quarters_of_zero_weight u b h q
      hu hbn hbs hbb hh hhpos hq hqsymm hfeas hbz

end ShieldsKazarinoff.NineQuarters
