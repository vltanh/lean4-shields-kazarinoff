import ShieldsKazarinoff.MedianEqualityFinite

/-!
# What equality in the median hierarchy forces

The conclusions in this module are derived from the equality of the actual
sum of distances to closed faces. In particular, zero-radius vertices are
excluded by the equality argument itself when the total radius is positive.
Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def medianSampleNorm (N m : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) * ((N : ℝ) - m) / ((N : ℝ) - 1))

lemma medianSampleNorm_pos (N m : ℕ) (hN : 3 ≤ N) (hm : 2 ≤ m)
    (hmN : m < N) : 0 < medianSampleNorm N m := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmNr : (m : ℝ) < N := by exact_mod_cast hmN
  apply Real.sqrt_pos.2
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

lemma medianSampleNorm_sq (N m : ℕ) (hN : 3 ≤ N) (hm : 2 ≤ m)
    (hmN : m < N) : (medianSampleNorm N m) ^ 2 =
      (m : ℝ) * ((N : ℝ) - m) / ((N : ℝ) - 1) := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmNr : (m : ℝ) < N := by exact_mod_cast hmN
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))

/-- Equality forces every face bound and every weighted conditional bound in
the proof of the hierarchy to be an equality. No equality data are assumed. -/
lemma hierarchy_equality_saturates {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    (∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      faceDistance V P S = ((∑ i ∈ S, ‖V i - P‖) *
        ‖∑ i ∈ S, d.direction i‖) / (m : ℝ) ^ 2) ∧
    (∀ i, ‖V i - P‖ * (∑ S ∈ (Finset.univ.powersetCard m).filter
        (fun S : Finset ι => i ∈ S), ‖∑ j ∈ S, d.direction j‖) =
      ‖V i - P‖ * ((Nat.choose (Fintype.card ι - 1) (m - 1) : ℝ) *
        medianSampleNorm (Fintype.card ι) m)) := by
  classical
  let r : ι → ℝ := fun i => ‖V i - P‖
  let a : Finset ι → ℝ := fun S => ‖∑ i ∈ S, d.direction i‖
  let K : ℝ := Nat.choose (Fintype.card ι - 1) (m - 1)
  let t : ℝ := medianSampleNorm (Fintype.card ι) m
  let A : ℝ := ∑ S ∈ Finset.univ.powersetCard m,
    ((∑ i ∈ S, r i) * a S) / (m : ℝ) ^ 2
  let B : ℝ := ∑ i, r i * (∑ S ∈ (Finset.univ.powersetCard m).filter
    (fun S : Finset ι => i ∈ S), a S)
  let C : ℝ := ∑ i, r i * (K * t)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hpoint (S : Finset ι) (hS : S ∈ Finset.univ.powersetCard m) :
      faceDistance V P S ≤ ((∑ i ∈ S, r i) * a S) / (m : ℝ) ^ 2 := by
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    calc
      _ ≤ ((∑ i ∈ S, ‖V i - P‖) / (S.card : ℝ) ^ 2) *
          ‖∑ i ∈ S, d.direction i‖ := harmonic_face_bound V P d S hne
      _ = _ := by rw [hcard]; dsimp [r, a]; ring
  have hconditional (i : ι) :
      r i * (∑ S ∈ (Finset.univ.powersetCard m).filter
        (fun S : Finset ι => i ∈ S), a S) ≤ r i * (K * t) := by
    by_cases hi : V i = P
    · simp [r, hi]
    · exact mul_le_mul_of_nonneg_left
        (conditional_norm_bound d.direction d.norm_le d.balance hN m hm hmN i
          (d.unit_of_ne hi)) (norm_nonneg _)
  have hEA : faceDistanceSum V P m ≤ A := Finset.sum_le_sum hpoint
  have hAB : A = B / (m : ℝ) ^ 2 := by
    dsimp [A, B]
    rw [← Finset.sum_div, weighted_subset_sum_exchange]
  have hBC : B ≤ C := Finset.sum_le_sum (fun i _ => hconditional i)
  have hR : (∑ i, r i) = radiusSum V P := by
    simp only [r, radiusSum, dist_eq_norm, norm_sub_rev]
  have hC : C / (m : ℝ) ^ 2 =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P := by
    dsimp [C]
    rw [← Finset.sum_mul, hR]
    calc
      _ = (K / (m : ℝ) ^ 2 * t) * radiusSum V P := by ring
      _ = _ := by
        rw [show K / (m : ℝ) ^ 2 * t = hierarchyCoefficient (Fintype.card ι) m from
          hierarchyCoefficient_eq_incidence (Fintype.card ι) m hN hm hmN]
  have hAC : A ≤ C / (m : ℝ) ^ 2 := by
    rw [hAB]
    exact div_le_div_of_nonneg_right hBC (sq_nonneg _)
  have hEAeq : faceDistanceSum V P m = A := by
    apply le_antisymm hEA
    rw [heq]
    simpa only [hC] using hAC
  have hBCeq : B = C := by
    have hdiv : B / (m : ℝ) ^ 2 = C / (m : ℝ) ^ 2 := by
      rw [← hAB, ← hEAeq, heq, hC]
    have hmul := congrArg (fun x : ℝ => x * (m : ℝ) ^ 2) hdiv
    simpa only [div_mul_cancel₀ _ (pow_ne_zero _ hm0)] using hmul
  constructor
  · exact term_eq_of_sum_eq hpoint hEAeq
  · exact fun i => term_eq_of_sum_eq (fun i _ => hconditional i) hBCeq i (Finset.mem_univ i)

/-- Saturation of a positive-radius conditional Cauchy bound makes every
containing subset have the same positive direction-sum norm. -/
lemma subset_norm_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P)
    (i : ι) (hi : 0 < ‖V i - P‖) :
    ∀ S ∈ (Finset.univ : Finset ι).powersetCard m, i ∈ S →
      ‖∑ j ∈ S, d.direction j‖ = medianSampleNorm (Fintype.card ι) m := by
  let F : Finset (Finset ι) := (Finset.univ.powersetCard m).filter
    (fun S : Finset ι => i ∈ S)
  have hcard : F.card = Nat.choose (Fintype.card ι - 1) (m - 1) :=
    card_containing_one Finset.univ m (by omega) i (Finset.mem_univ i)
  have hweighted := (hierarchy_equality_saturates d hN m hm hmN heq).2 i
  have hfirst : (∑ S ∈ F, ‖∑ j ∈ S, d.direction j‖) =
      (F.card : ℝ) * medianSampleNorm (Fintype.card ι) m := by
    rw [hcard]
    exact (mul_left_cancel₀ (ne_of_gt hi)) hweighted
  have hVi : V i ≠ P := by
    intro h
    simpa [h] using hi
  have hsecond : (∑ S ∈ F, ‖∑ j ∈ S, d.direction j‖ ^ 2) ≤
      (F.card : ℝ) * (medianSampleNorm (Fintype.card ι) m) ^ 2 := by
    rw [hcard, medianSampleNorm_sq (Fintype.card ι) m hN hm hmN]
    exact conditional_norm_sq_bound d.direction d.norm_le d.balance hN m hm hmN i
      (d.unit_of_ne hVi)
  have hall := constant_of_first_second_moments F
    (fun S => ‖∑ j ∈ S, d.direction j‖)
    (medianSampleNorm (Fintype.card ι) m) hfirst hsecond
  intro S hS hiS
  exact hall S (Finset.mem_filter.mpr ⟨hS, hiS⟩)

/-- Positive total radius and equality rule out a vertex at the median. -/
lemma positive_radii_of_hierarchy_equality {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    ∀ i, 0 < ‖V i - P‖ := by
  have hsum : 0 < ∑ i, ‖V i - P‖ := by
    simpa only [radiusSum, dist_eq_norm, norm_sub_rev] using hR
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => norm_nonneg (V i - P))).mp hsum
  intro j
  by_contra hj
  have hj0 : ‖V j - P‖ = 0 := le_antisymm (le_of_not_gt hj) (norm_nonneg _)
  have hVj : V j = P := sub_eq_zero.mp (norm_eq_zero.mp hj0)
  obtain ⟨S, hSU, hcard, hiS, hjS⟩ := exists_subset_pair_card
    (Finset.univ : Finset ι) i j (Finset.mem_univ i) (Finset.mem_univ j)
    m hm (by simpa using Nat.le_of_lt hmN)
  have hS : S ∈ (Finset.univ : Finset ι).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨hSU, hcard⟩
  have hnorm := subset_norm_of_hierarchy_equality d hN m hm hmN heq i hi S hS hiS
  have hface := (hierarchy_equality_saturates d hN m hm hmN heq).1 S hS
  have hd0 : faceDistance V P S = 0 := by
    apply Metric.infDist_zero_of_mem
    simpa only [hVj] using vertex_mem_indexedFace V hjS
  have hRS : 0 < ∑ k ∈ S, ‖V k - P‖ := by
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun k _ => norm_nonneg (V k - P)) hiS)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [hd0, hnorm] at hface
  have hpositive : 0 < ((∑ k ∈ S, ‖V k - P‖) * medianSampleNorm (Fintype.card ι) m) /
      (m : ℝ) ^ 2 :=
    div_pos (mul_pos hRS (medianSampleNorm_pos (Fintype.card ι) m hN hm hmN))
      (sq_pos_of_pos hmpos)
  linarith

end ShieldsKazarinoff.Median
