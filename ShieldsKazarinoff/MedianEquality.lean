import ShieldsKazarinoff.MedianEqualityFaces

/-!
# Converse classification of equality in the geometric-median hierarchy

For every `N ≥ 3` and `2 ≤ m < N`, positive-radius equality in the actual
sum of distances to all closed `m`-vertex faces is equivalent to the regular
simplex Gram matrix, centered at the genuine geometric median. No affine
independence, noncoincidence, or equality certificate is a hypothesis.

The zero-radius case is separately classified as the all-coincident family.
All source is an uncompiled draft; no build or evaluator has been run.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For faces of size at least three, the closest-centroid equations force
all off-diagonal entries in a Gram column to agree. This includes `m=N-1`.
Constant subset norms alone would not prove that endpoint case. -/
lemma gram_row_difference_zero (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (hN : 3 ≤ Fintype.card ι) (m : ℕ) (hm : 3 ≤ m) (hmN : m < Fintype.card ι)
    (horth : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      ∀ i ∈ S, ∀ j ∈ S, (∑ k ∈ S, ⟪u i - u j, u k⟫_ℝ) = 0)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪u i, u k⟫_ℝ = ⟪u j, u k⟫_ℝ := by
  let T : Finset ι := (Finset.univ.erase i).erase j
  let f : ι → ℝ := fun l => ⟪u i - u j, u l⟫_ℝ
  have hjT : j ∈ (Finset.univ : Finset ι).erase i := by simp [hij.symm]
  have hTcard : T.card = Fintype.card ι - 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hjT,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hsub (A : Finset ι) (hAT : A ⊆ T) (hAm : A.card = m - 2) :
      (∑ l ∈ A, f l) = 0 := by
    have hAi : i ∉ A := by
      intro h
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hAT h)).2).1 rfl
    have hAj : j ∉ A := by
      intro h
      exact (Finset.mem_erase.mp (hAT h)).1 rfl
    have hiins : i ∉ insert j A := by simp [hij, hAi]
    have hcard : (insert i (insert j A)).card = m := by
      rw [Finset.card_insert_of_notMem hiins, Finset.card_insert_of_notMem hAj, hAm]
      omega
    have hS : insert i (insert j A) ∈ (Finset.univ : Finset ι).powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    have hs := horth (insert i (insert j A)) hS i (by simp) j (by simp)
    change (∑ l ∈ insert i (insert j A), f l) = 0 at hs
    rw [Finset.sum_insert hiins, Finset.sum_insert hAj] at hs
    have hcancel : f i + f j = 0 := by
      dsimp [f]
      rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hu i, hu j, real_inner_comm (u i) (u j)]
      ring
    linarith
  have hkT : k ∈ T := by simp [T, hik.symm, hjk.symm]
  have hz := eq_zero_of_fixed_card_sums T f (m - 2) (by omega)
    (by rw [hTcard]; omega) hsub k hkT
  simpa only [f, inner_sub_left, sub_eq_zero] using hz

/-- An elementary Gram reconstruction from the exact equality consequences.
The two-point subset case uses the constant norm of pair sums; all larger
subsets use closest-centroid orthogonality and subset exchange. -/
lemma unit_gram_of_subset_equalities (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (hbal : (∑ i, u i) = 0) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hnorm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      ‖∑ k ∈ S, u k‖ = medianSampleNorm (Fintype.card ι) m)
    (horth : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      ∀ i ∈ S, ∀ j ∈ S, (∑ k ∈ S, ⟪u i - u j, u k⟫_ℝ) = 0) :
    ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = -1 / ((Fintype.card ι : ℝ) - 1) := by
  have hNr : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hden : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  intro i j hij
  by_cases hm2 : m = 2
  · subst m
    have hS : ({i, j} : Finset ι) ∈ (Finset.univ : Finset ι).powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, by simp [hij]⟩
    have hnormpair : ‖u i + u j‖ = medianSampleNorm (Fintype.card ι) 2 := by
      simpa [hij] using hnorm {i, j} hS
    have hsq := congrArg (fun x : ℝ => x ^ 2) hnormpair
    rw [norm_add_sq_real, hu i, hu j,
      medianSampleNorm_sq (Fintype.card ι) 2 hN (by omega) hmN] at hsq
    norm_num only [Nat.cast_ofNat, one_pow] at hsq
    have hmul := (eq_div_iff hden).mp hsq
    apply (eq_div_iff hden).mpr
    nlinarith only [hmul]
  · have hm3 : 3 ≤ m := by omega
    have hcol (k : ι) (hkj : k ≠ j) : ⟪u k, u j⟫_ℝ = ⟪u i, u j⟫_ℝ := by
      by_cases hki : k = i
      · simpa only [hki]
      · exact gram_row_difference_zero u hu hN m hm3 hmN horth k i j hki hkj hij
    have hsum : (∑ k, ⟪u k, u j⟫_ℝ) = 0 := by
      rw [← sum_inner, hbal, inner_zero_left]
    have hentry (k : ι) : ⟪u k, u j⟫_ℝ =
        if k = j then 1 else ⟪u i, u j⟫_ℝ := by
      by_cases hkj : k = j
      · subst k
        simp only [if_pos rfl, real_inner_self_eq_norm_sq, hu j, one_pow]
      · rw [if_neg hkj, hcol k hkj]
    rw [Finset.sum_congr rfl (fun k _ => hentry k),
      sum_ite_one Finset.univ j (Finset.mem_univ j) 1 ⟪u i, u j⟫_ℝ,
      Finset.card_univ] at hsum
    apply (eq_div_iff hden).mpr
    nlinarith only [hsum]

/-- The complete necessity direction, derived from equality in the original
closed-face distance sum. Coincident or zero-radius vertices are not excluded
by a hypothesis; the proof rules them out when the total radius is positive. -/
theorem regularGram_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    RegularGram V P (radiusSum V P / (Fintype.card ι : ℝ)) := by
  let r : ℝ := radiusSum V P / (Fintype.card ι : ℝ)
  have hradii := positive_radii_of_hierarchy_equality d hN m hm hmN hR heq
  have hu (i : ι) : ‖d.direction i‖ = 1 := by
    apply d.unit_of_ne
    intro h
    have hh := hradii i
    simpa [h] using hh
  have hnorm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      ‖∑ k ∈ S, d.direction k‖ = medianSampleNorm (Fintype.card ι) m := by
    intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact subset_norm_of_hierarchy_equality d hN m hm hmN heq i (hradii i) S hS hi
  have horth : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      ∀ i ∈ S, ∀ j ∈ S,
        (∑ k ∈ S, ⟪d.direction i - d.direction j, d.direction k⟫_ℝ) = 0 := by
    intro S hS i hi j hj
    exact subset_inner_difference_of_hierarchy_equality d hN m hm hmN hR heq S hS i j hi hj
  have hgram := unit_gram_of_subset_equalities d.direction hu d.balance hN m hm hmN hnorm horth
  have hvec (i : ι) : V i - P = r • d.direction i := by
    have h := (d.radial i).symm
    rw [radius_eq_mean_of_hierarchy_equality d hN m hm hmN hR heq i] at h
    exact h
  intro i j
  rw [hvec i, hvec j, real_inner_smul_left, real_inner_smul_right]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hu i]
    dsimp [r]
    ring
  · rw [if_neg hij, hgram i j hij]
    dsimp [r]
    ring

/-- **Converse equality classification at an actual geometric median.**
For every admissible face size, positive-radius equality is equivalent to a
regular simplex centered at that median, with circumradius `R/N`. -/
theorem geometricMedian_equality_iff_regular (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P) :
    faceDistanceSum V P m = hierarchyCoefficient (Fintype.card ι) m * radiusSum V P ↔
      RegularGram V P (radiusSum V P / (Fintype.card ι : ℝ)) := by
  constructor
  · intro heq
    obtain ⟨d⟩ := balancedDirections_of_median V P hP
    exact regularGram_of_hierarchy_equality d hN m hm hmN hR heq
  · intro hregular
    exact regular_hierarchy_equality V P (radiusSum V P / (Fintype.card ι : ℝ))
      (div_nonneg hR.le (Nat.cast_nonneg _)) hregular hN m hm hmN

lemma radiusSum_eq_zero_iff (V : ι → E) (P : E) :
    radiusSum V P = 0 ↔ ∀ i, V i = P := by
  constructor
  · intro h
    have hz : (∑ i, ‖V i - P‖) = 0 := by
      simpa only [radiusSum, dist_eq_norm, norm_sub_rev] using h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
      norm_nonneg (V i - P))).mp hz
    intro i
    exact sub_eq_zero.mp (norm_eq_zero.mp (hi i (Finset.mem_univ i)))
  · intro h
    simp only [radiusSum, h, dist_self, Finset.sum_const_zero]

lemma coincident_faceDistanceSum (V : ι → E) (P : E)
    (hV : ∀ i, V i = P) (m : ℕ) (hm : 1 ≤ m) : faceDistanceSum V P m = 0 := by
  apply Finset.sum_eq_zero
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  apply Metric.infDist_zero_of_mem
  simpa only [hV i] using vertex_mem_indexedFace V hi

/-- The only degenerate equality family is the all-coincident family.
The nondegenerate alternative is precisely the centered regular Gram matrix. -/
theorem geometricMedian_equality_iff_coincident_or_regular (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι) :
    faceDistanceSum V P m = hierarchyCoefficient (Fintype.card ι) m * radiusSum V P ↔
      (∀ i, V i = P) ∨ (0 < radiusSum V P ∧
        RegularGram V P (radiusSum V P / (Fintype.card ι : ℝ))) := by
  have hRnonneg : 0 ≤ radiusSum V P := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  constructor
  · intro heq
    by_cases hR : radiusSum V P = 0
    · exact Or.inl ((radiusSum_eq_zero_iff V P).mp hR)
    · have hpos : 0 < radiusSum V P := lt_of_le_of_ne hRnonneg (Ne.symm hR)
      exact Or.inr ⟨hpos, (geometricMedian_equality_iff_regular V P hP hN m hm hmN hpos).mp heq⟩
  · rintro (hcoincident | ⟨hR, hregular⟩)
    · rw [coincident_faceDistanceSum V P hcoincident m (by omega),
        (radiusSum_eq_zero_iff V P).mpr hcoincident, mul_zero]
    · exact (geometricMedian_equality_iff_regular V P hP hN m hm hmN hR).mpr hregular

/-- Equality at one nontrivial face size forces equality at every other
nontrivial face size. This is a consequence of the converse, not a hypothesis. -/
theorem geometricMedian_equality_all_levels (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P)
    (k : ℕ) (hk : 2 ≤ k) (hkN : k < Fintype.card ι) :
    faceDistanceSum V P k = hierarchyCoefficient (Fintype.card ι) k * radiusSum V P := by
  apply (geometricMedian_equality_iff_coincident_or_regular V P hP hN k hk hkN).mpr
  exact (geometricMedian_equality_iff_coincident_or_regular V P hP hN m hm hmN).mp heq

end ShieldsKazarinoff.Median
