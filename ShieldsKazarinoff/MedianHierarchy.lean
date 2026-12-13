import ShieldsKazarinoff.MedianSampling

/-!
# The closed-face hierarchy at a geometric median

The theorem concerns the actual sum of distances to convex hulls of all
indexed subsets of a prescribed size. The geometric-median hypothesis is
a global minimum of the sum of vertex distances, not a supplied optimality
certificate. Coincident vertices and a median at a vertex are permitted.

Uncompiled source draft. No computer search occurs in the mathematical proof.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient for `m` vertices per closed face in an `N`-point family. -/
def hierarchyCoefficient (N m : ℕ) : ℝ :=
  (Nat.choose N m : ℝ) / (N : ℝ) *
    Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1)))

lemma hierarchyCoefficient_eq_incidence (N m : ℕ)
    (hN : 3 ≤ N) (hm : 2 ≤ m) (hmN : m < N) :
    (Nat.choose (N - 1) (m - 1) : ℝ) / (m : ℝ) ^ 2 *
      Real.sqrt ((m : ℝ) * ((N : ℝ) - m) / ((N : ℝ) - 1)) =
    hierarchyCoefficient N m := by
  let a : ℝ := ((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1))
  let b : ℝ := (m : ℝ) * ((N : ℝ) - m) / ((N : ℝ) - 1)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmNr : (m : ℝ) < N := by exact_mod_cast hmN
  have hn : (N : ℝ) ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hba : b = (m : ℝ) ^ 2 * a := by dsimp [a, b]; field_simp [hm0, hn1]; ring
  have hsqrt : Real.sqrt b = (m : ℝ) * Real.sqrt a := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, hba]
  change (Nat.choose (N - 1) (m - 1) : ℝ) / (m : ℝ) ^ 2 * Real.sqrt b =
    (Nat.choose N m : ℝ) / (N : ℝ) * Real.sqrt a
  rw [hsqrt]
  have hinc := choose_incidence N m (by omega) (by omega)
  have hscaled := congrArg (fun t : ℝ => t * (m : ℝ) * Real.sqrt a) hinc
  field_simp [hm0, hn]
  nlinarith only [hscaled]

lemma weighted_subset_sum_exchange (m : ℕ) (r : ι → ℝ) (a : Finset ι → ℝ) :
    (∑ S ∈ Finset.univ.powersetCard m, (∑ i ∈ S, r i) * a S) =
      ∑ i, r i *
        ∑ S ∈ (Finset.univ.powersetCard m).filter (fun S : Finset ι => i ∈ S), a S := by
  classical
  calc
    _ = ∑ S ∈ Finset.univ.powersetCard m, ∑ i,
        if i ∈ S then r i * a S else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_mul]
      exact sum_over_subset_eq_indicator (E := ℝ) Finset.univ S
        (Finset.subset_univ S) (fun i => r i * a S)
    _ = ∑ i, ∑ S ∈ Finset.univ.powersetCard m,
        if i ∈ S then r i * a S else 0 := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- The hierarchy from balanced directions, with no assumption on distinctness
or on whether the reference point coincides with a vertex. -/
theorem BalancedDirections.faceDistanceSum_le {V : ι → E} {P : E}
    (d : BalancedDirections V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι) :
    faceDistanceSum V P m ≤ hierarchyCoefficient (Fintype.card ι) m * radiusSum V P := by
  classical
  let r : ι → ℝ := fun i => ‖V i - P‖
  let a : Finset ι → ℝ := fun S => ‖∑ i ∈ S, d.direction i‖
  let K : ℝ := Nat.choose (Fintype.card ι - 1) (m - 1)
  let b : ℝ := (m : ℝ) * ((Fintype.card ι : ℝ) - m) /
    ((Fintype.card ι : ℝ) - 1)
  have hr (i : ι) : 0 ≤ r i := norm_nonneg _
  have hR : (∑ i, r i) = radiusSum V P := by
    simp only [r, radiusSum, dist_eq_norm, norm_sub_rev]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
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
          (fun S : Finset ι => i ∈ S), a S) ≤ r i * (K * Real.sqrt b) := by
    by_cases hi : V i = P
    · simp [r, hi]
    · exact mul_le_mul_of_nonneg_left
        (conditional_norm_bound d.direction d.norm_le d.balance hN m hm hmN i
          (d.unit_of_ne hi)) (hr i)
  calc
    faceDistanceSum V P m ≤ ∑ S ∈ Finset.univ.powersetCard m,
        ((∑ i ∈ S, r i) * a S) / (m : ℝ) ^ 2 :=
      Finset.sum_le_sum hpoint
    _ = (∑ i, r i * ∑ S ∈ (Finset.univ.powersetCard m).filter
        (fun S : Finset ι => i ∈ S), a S) / (m : ℝ) ^ 2 := by
      rw [← Finset.sum_div, weighted_subset_sum_exchange]
    _ ≤ (∑ i, r i * (K * Real.sqrt b)) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hconditional i))
        (sq_nonneg _)
    _ = (K / (m : ℝ) ^ 2 * Real.sqrt b) * radiusSum V P := by
      rw [← Finset.sum_mul, hR]
      ring
    _ = _ := by rw [hierarchyCoefficient_eq_incidence (Fintype.card ι) m hN hm hmN]

/-- **All-face geometric-median inequality.** The hypothesis is the actual
global minimizing property of the sum of Euclidean distances. -/
theorem geometricMedian_faceDistanceSum_le (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι) :
    faceDistanceSum V P m ≤ hierarchyCoefficient (Fintype.card ι) m * radiusSum V P := by
  obtain ⟨d⟩ := balancedDirections_of_median V P hP
  exact d.faceDistanceSum_le hN m hm hmN

/-- The edge instance for four indexed points in any finite-dimensional
real inner-product space. -/
theorem geometricMedian_four_edges (V : Fin 4 → E) (P : E)
    (hP : IsGeometricMedian V P) :
    faceDistanceSum V P 2 ≤ Real.sqrt 3 / 2 * radiusSum V P := by
  have h := geometricMedian_faceDistanceSum_le V P hP (by decide) 2 (by decide) (by decide)
  have hc : hierarchyCoefficient 4 2 = Real.sqrt 3 / 2 := by
    norm_num [hierarchyCoefficient, Nat.choose]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hroot : 3 * Real.sqrt (1 / 3) = Real.sqrt 3 := by
      apply (sq_eq_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)).mp
      nlinarith only [hs, ht]
    nlinarith only [hroot]
  simpa only [Fintype.card_fin, hc] using h

/-- The triangular-face instance for four indexed points. -/
theorem geometricMedian_four_faces (V : Fin 4 → E) (P : E)
    (hP : IsGeometricMedian V P) :
    faceDistanceSum V P 3 ≤ radiusSum V P / 3 := by
  have h := geometricMedian_faceDistanceSum_le V P hP (by decide) 3 (by decide) (by decide)
  have hc : hierarchyCoefficient 4 3 = 1 / 3 := by
    norm_num [hierarchyCoefficient, Nat.choose, Real.sqrt_div]
  rw [Fintype.card_fin, hc] at h
  simpa only [one_div_mul_eq_div] using h

end ShieldsKazarinoff.Median
