import ShieldsKazarinoff.MedianRegular
import ShieldsKazarinoff.Sharpness

/-!
# Explicit configurations attaining the median hierarchy

The general model is the centered standard simplex in real coordinate
space. An additional four-point construction lives directly in three
dimensions. No numerical search is used. Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

def simplexModel (N : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single i 1 - (N : ℝ)⁻¹ • ∑ j : Fin N, EuclideanSpace.single j 1

def simplexModelRadius (N : ℕ) : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))

lemma simplexModel_inner (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    ⟪simplexModel N i, simplexModel N j⟫_ℝ =
      if i = j then 1 - (N : ℝ)⁻¹ else -(N : ℝ)⁻¹ := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun k => EuclideanSpace.single k 1
  let T : EuclideanSpace ℝ (Fin N) := ∑ k, e k
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hbase (a b : Fin N) : ⟪e a, e b⟫_ℝ = if a = b then 1 else 0 := by
    simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]
  have hleft (a : Fin N) : ⟪e a, T⟫_ℝ = 1 := by
    dsimp [T]
    rw [inner_sum]
    simp [hbase]
  have hright (a : Fin N) : ⟪T, e a⟫_ℝ = 1 := by
    rw [real_inner_comm (e a) T]
    exact hleft a
  have hTT : ⟪T, T⟫_ℝ = (N : ℝ) := by
    change ⟪∑ k, e k, T⟫_ℝ = _
    rw [sum_inner]
    simp only [hleft, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  change ⟪e i - (N : ℝ)⁻¹ • T, e j - (N : ℝ)⁻¹ • T⟫_ℝ = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hbase, hleft, hright, hTT]
  split_ifs <;> field_simp [hn] <;> ring

lemma simplexModel_radius_pos (N : ℕ) (hN : 2 ≤ N) : 0 < simplexModelRadius N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

lemma simplexModel_regular (N : ℕ) (hN : 2 ≤ N) :
    RegularGram (simplexModel N) 0 (simplexModelRadius N) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hr : simplexModelRadius N ^ 2 = ((N : ℝ) - 1) / (N : ℝ) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  intro i j
  simp only [sub_zero, simplexModel_inner N (by omega), Fintype.card_fin]
  split_ifs <;> rw [hr] <;> field_simp [hn0, hn1] <;> ring

theorem simplexModel_median (N : ℕ) (hN : 2 ≤ N) :
    IsGeometricMedian (simplexModel N) 0 :=
  regular_isGeometricMedian (simplexModel N) 0 (simplexModelRadius N)
    (simplexModel_radius_pos N hN) (simplexModel_regular N hN) (by simpa using hN)

theorem simplexModel_equality (N m : ℕ) (hN : 3 ≤ N) (hm : 2 ≤ m) (hmN : m < N) :
    faceDistanceSum (simplexModel N) 0 m =
      hierarchyCoefficient N m * radiusSum (simplexModel N) 0 := by
  simpa only [Fintype.card_fin] using
    regular_hierarchy_equality (simplexModel N) 0 (simplexModelRadius N)
      (simplexModel_radius_pos N (by omega)).le (simplexModel_regular N (by omega))
      (by simpa using hN) m hm (by simpa using hmN)

/-- Any universal coefficient for `N` points at a geometric median is at
least the stated coefficient. The explicit family lies in `ℝ^N`. -/
theorem hierarchyCoefficient_optimal (N m : ℕ) (hN : 3 ≤ N)
    (hm : 2 ≤ m) (hmN : m < N) (c : ℝ)
    (hc : ∀ (V : Fin N → EuclideanSpace ℝ (Fin N)) (P : EuclideanSpace ℝ (Fin N)),
      IsGeometricMedian V P → faceDistanceSum V P m ≤ c * radiusSum V P) :
    hierarchyCoefficient N m ≤ c := by
  have h := hc (simplexModel N) 0 (simplexModel_median N (by omega))
  rw [simplexModel_equality N m hN hm hmN] at h
  have hR : 0 < radiusSum (simplexModel N) 0 := by
    have hr := simplexModel_radius_pos N (by omega)
    have hnorm (i : Fin N) : dist 0 (simplexModel N i) = simplexModelRadius N := by
      rw [dist_zero_left]
      simpa only [sub_zero] using
        regular_norm (simplexModel N) 0 (simplexModelRadius N) hr.le
          (simplexModel_regular N (by omega)) i
    unfold radiusSum
    simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) hr
  exact (mul_le_mul_right hR).mp h

def regularTetrahedron : Config :=
  ![vec3 1 1 1, vec3 1 (-1) (-1), vec3 (-1) 1 (-1), vec3 (-1) (-1) 1]

lemma regularTetrahedron_gram : RegularGram regularTetrahedron 0 (Real.sqrt 3) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regularTetrahedron, vec3, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_succ, Real.sq_sqrt]

theorem regularTetrahedron_median : IsGeometricMedian regularTetrahedron 0 :=
  regular_isGeometricMedian regularTetrahedron 0 (Real.sqrt 3)
    (Real.sqrt_pos.mpr (by norm_num)) regularTetrahedron_gram (by decide)

theorem regularTetrahedron_equality (m : ℕ) (hm : 2 ≤ m) (hm4 : m < 4) :
    faceDistanceSum regularTetrahedron 0 m =
      hierarchyCoefficient 4 m * radiusSum regularTetrahedron 0 := by
  simpa only [Fintype.card_fin] using
    regular_hierarchy_equality regularTetrahedron 0 (Real.sqrt 3)
      (Real.sqrt_nonneg _) regularTetrahedron_gram (by decide) m hm hm4

end ShieldsKazarinoff.Median
