import ShieldsKazarinoff.ShieldsVertexGeneral
import ShieldsKazarinoff.SimplexGeneralCoordinates

/-!
# Sharpness in the actual simplex dimension

In `ℝ^n`, let `T = (1,…,1)` and `Wᵢ = n eᵢ - T`. The `n` vertices
`T + ε Wᵢ` lie in a hyperplane perpendicular to `T`; the last vertex is
`-ε T`. The origin is strictly interior for every `ε > 0`. The base edges
stay at distance at least `‖T‖`, while the sum of vertex distances tends to
`n ‖T‖`. Explicit estimates establish the optimal coefficient `(n-1)/2`.

The construction, affine independence, and interior claim are derived
from the coordinates below. No geometric certificates are assumed.
Uncompiled source draft; no numerical limiting calculation is used.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.VertexGeneralSharpness
open FiniteGeometry

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def axis (n : ℕ) : Space n := WithLp.toLp 2 (fun _ => 1)

@[simp] lemma axis_apply (n : ℕ) (j : Fin n) : axis n j = 1 := rfl

def baseVector (n : ℕ) (i : Fin n) : Space n :=
  (n : ℝ) • EuclideanSpace.single i 1 - axis n

def configuration (n : ℕ) (ε : ℝ) : Fin (n + 1) → Space n :=
  Fin.lastCases ((-ε) • axis n) (fun i => axis n + ε • baseVector n i)

@[simp] lemma configuration_base (n : ℕ) (ε : ℝ) (i : Fin n) :
    configuration n ε i.castSucc = axis n + ε • baseVector n i := by
  simp [configuration]

@[simp] lemma configuration_apex (n : ℕ) (ε : ℝ) :
    configuration n ε (Fin.last n) = (-ε) • axis n := by simp [configuration]

lemma configuration_base_apply (n : ℕ) (ε : ℝ) (i j : Fin n) :
    configuration n ε i.castSucc j =
      1 - ε + ε * (n : ℝ) * (if i = j then 1 else 0) := by
  simp only [configuration_base, baseVector, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, axis_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> ring

lemma axis_norm_pos (n : ℕ) (hn : 0 < n) : 0 < ‖axis n‖ := by
  apply norm_pos_iff.mpr
  intro h
  have h₀ := congrArg (fun X : Space n => X ⟨0, hn⟩) h
  simpa using h₀

lemma inner_axis_axis (n : ℕ) : ⟪axis n, axis n⟫_ℝ = (n : ℝ) := by
  simp [PiLp.inner_apply, Real.inner_apply]

lemma inner_axis_baseVector (n : ℕ) (i : Fin n) :
    ⟪axis n, baseVector n i⟫_ℝ = 0 := by
  simp [baseVector, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, inner_axis_axis]

lemma inner_axis_base (n : ℕ) (ε : ℝ) (i : Fin n) :
    ⟪axis n, configuration n ε i.castSucc⟫_ℝ = (n : ℝ) := by
  simp [configuration_base, inner_add_right, real_inner_smul_right,
    inner_axis_baseVector, inner_axis_axis]

lemma combination_apply (n : ℕ) (ε : ℝ) (w : Fin (n + 1) → ℝ) (j : Fin n) :
    (∑ i, w i • configuration n ε i) j =
      (1 - ε) * (∑ i : Fin n, w i.castSucc) +
        ε * (n : ℝ) * w j.castSucc - ε * w (Fin.last n) := by
  have heval : (∑ i, w i • configuration n ε i) j =
      ∑ i, w i * configuration n ε i j := by
    change (EuclideanSpace.projₗ (𝕜 := ℝ) j) (∑ i, w i • configuration n ε i) = _
    rw [map_sum]
    simp
  rw [heval, Fin.sum_univ_castSucc]
  simp only [configuration_base_apply, configuration_apex, PiLp.smul_apply,
    axis_apply, smul_eq_mul]
  have hterm (i : Fin n) :
      w i.castSucc * (1 - ε + ε * (n : ℝ) * (if i = j then 1 else 0)) =
        (1 - ε) * w i.castSucc +
          ε * (n : ℝ) * (if i = j then w i.castSucc else 0) := by
    split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem configuration_affineIndependent (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) : AffineIndependent ℝ (configuration n ε) := by
  apply (SimplexGeneral.affineIndependent_iff_weights _).mpr
  intro w hs hv
  let B : ℝ := ∑ i : Fin n, w i.castSucc
  have hs' : B + w (Fin.last n) = 0 := by
    simpa only [Fin.sum_univ_castSucc] using hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have haxis := congrArg (fun X : Space n => ⟪axis n, X⟫_ℝ) hv
  rw [inner_sum, inner_zero_right, Fin.sum_univ_castSucc] at haxis
  simp only [real_inner_smul_right, inner_axis_base, configuration_apex,
    real_inner_smul_right, inner_axis_axis, ← Finset.sum_mul] at haxis
  have hB : B = ε * w (Fin.last n) := by
    have hz : (n : ℝ) * (B - ε * w (Fin.last n)) = 0 := by
      dsimp [B]
      nlinarith [haxis]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hnR))
  have hlast : w (Fin.last n) = 0 := by
    have hz : (1 + ε) * w (Fin.last n) = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (by linarith))
  have hB0 : B = 0 := by simpa only [hlast, mul_zero] using hB
  have hbase (j : Fin n) : w j.castSucc = 0 := by
    have hj := congrArg (fun X : Space n => X j) hv
    rw [combination_apply] at hj
    change (1 - ε) * B + ε * (n : ℝ) * w j.castSucc - ε * w (Fin.last n) = 0 at hj
    rw [hB0, hlast, mul_zero, mul_zero, zero_add, sub_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left (ne_of_gt (mul_pos hε hnR))
  intro i
  exact Fin.lastCases hlast hbase i

def slice (n : ℕ) (ε : ℝ) (X : Space n) : ℝ :=
  ((∑ j, X j) / (n : ℝ) + ε) / (1 + ε)

def weights (n : ℕ) (ε : ℝ) (X : Space n) : Fin (n + 1) → ℝ :=
  Fin.lastCases (1 - slice n ε X)
    (fun i => (X i + ε - slice n ε X) / (ε * (n : ℝ)))

lemma weights_base_sum (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (X : Space n) :
    (∑ i : Fin n, weights n ε X i.castSucc) = slice n ε X := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hp : 1 + ε ≠ 0 := ne_of_gt (by linarith)
  simp only [weights, Fin.lastCases_castSucc, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [slice]
  field_simp [hn0, hε0, hp]
  ring

lemma weights_sum (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (X : Space n) :
    (∑ i, weights n ε X i) = 1 := by
  rw [Fin.sum_univ_castSucc, weights_base_sum n hn ε hε X]
  simp only [weights, Fin.lastCases_last]
  ring

lemma weights_combination (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (X : Space n) :
    (∑ i, weights n ε X i • configuration n ε i) = X := by
  apply PiLp.ext
  intro j
  rw [combination_apply, weights_base_sum n hn ε hε X]
  simp only [weights, Fin.lastCases_last, Fin.lastCases_castSucc]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  field_simp [ne_of_gt hε, hn0]
  ring

lemma weights_continuous (n : ℕ) (ε : ℝ) (i : Fin (n + 1)) :
    Continuous (fun X : Space n => weights n ε X i) := by
  cases i using Fin.lastCases <;> dsimp [weights, slice] <;> fun_prop

lemma weights_zero_pos (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (i : Fin (n + 1)) : 0 < weights n ε 0 i := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 1 + ε := by linarith
  have hs : slice n ε (0 : Space n) = ε / (1 + ε) := by simp [slice]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have heq : weights n ε 0 (Fin.last n) = 1 / (1 + ε) := by
      simp only [weights, Fin.lastCases_last, hs]
      field_simp [ne_of_gt hp]
      ring
    rw [heq]
    positivity
  · have heq : weights n ε 0 j.castSucc = ε / ((n : ℝ) * (1 + ε)) := by
      simp only [weights, Fin.lastCases_castSucc, PiLp.zero_apply, hs, zero_add]
      field_simp [ne_of_gt hp, ne_of_gt hnR, ne_of_gt hε]
      ring
    rw [heq]
    positivity

theorem zero_interior (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    (0 : Space n) ∈ interior (convexHull ℝ (Set.range (configuration n ε))) := by
  let U : Set (Space n) := {X | ∀ i, 0 < weights n ε X i}
  have hopen : IsOpen U := by
    have hU : U = ⋂ i, {X : Space n | 0 < weights n ε X i} := by
      ext X
      simp [U]
    rw [hU]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt continuous_const (weights_continuous n ε i))
  have hsub : U ⊆ convexHull ℝ (Set.range (configuration n ε)) := by
    intro X hX
    apply (encloses_iff_weights (configuration n ε) X).mpr
    exact ⟨weights n ε X, fun i => (hX i).le,
      weights_sum n hn ε hε X, weights_combination n hn ε hε X⟩
  exact interior_maximal hsub hopen (weights_zero_pos n hn ε hε)

lemma base_edge_lower (n : ℕ) (hn : 0 < n) (ε : ℝ) (i j : Fin n) :
    ‖axis n‖ ≤ segmentDistance0 (configuration n ε i.castSucc)
      (configuration n ε j.castSucc) := by
  have hT := axis_norm_pos n hn
  apply (Metric.le_infDist ⟨_, left_mem_segment ℝ _ _⟩).mpr
  intro X hX
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hX
  have hinner : ⟪axis n,
      a • configuration n ε i.castSucc + b • configuration n ε j.castSucc⟫_ℝ =
        ‖axis n‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_axis_base, inner_axis_base]
    have hnorm := real_inner_self_eq_norm_sq (axis n)
    rw [inner_axis_axis] at hnorm
    nlinarith
  have hC := real_inner_le_norm (axis n)
    (a • configuration n ε i.castSucc + b • configuration n ε j.castSucc)
  rw [hinner] at hC
  have hnorm : ‖axis n‖ ≤
      ‖a • configuration n ε i.castSucc + b • configuration n ε j.castSucc‖ := by
    apply (mul_le_mul_left hT).mp
    simpa only [pow_two] using hC
  simpa only [dist_zero_left] using hnorm

lemma edges_lower (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 * ‖axis n‖ ≤
      faceDistanceSum (configuration n ε) 0 2 := by
  rw [← edgeDistanceSum_eq_faceDistanceSum]
  calc
    _ = pairSum (fun (_ _ : Fin n) => ‖axis n‖) := by
      rw [pairSum_const, Fintype.card_fin]
    _ ≤ pairSum (fun (i j : Fin n) =>
        segmentDistance0 (configuration n ε i.castSucc) (configuration n ε j.castSucc)) :=
      pairSum_mono (fun i j _ => base_edge_lower n hn ε i j)
    _ ≤ edgeDistanceSum (configuration n ε) 0 :=
      pairSum_castSucc_le _ (fun i j _ => segmentDistance0_nonneg _ _)

def errorConstant (n : ℕ) : ℝ := (∑ i : Fin n, ‖baseVector n i‖) + ‖axis n‖

lemma errorConstant_pos (n : ℕ) (hn : 0 < n) : 0 < errorConstant n :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (axis_norm_pos n hn)

lemma radius_upper (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    radiusSum (configuration n ε) 0 ≤ (n : ℝ) * ‖axis n‖ + ε * errorConstant n := by
  unfold radiusSum
  simp only [dist_zero_left, Fin.sum_univ_castSucc, configuration_base, configuration_apex]
  have hbase (i : Fin n) :
      ‖axis n + ε • baseVector n i‖ ≤ ‖axis n‖ + ε * ‖baseVector n i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hε] using
      norm_add_le (axis n) (ε • baseVector n i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => hbase i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε]
  dsimp [errorConstant]
  linarith

end ShieldsKazarinoff.VertexGeneralSharpness

namespace ShieldsKazarinoff
open FiniteGeometry VertexGeneralSharpness

/-- Every smaller coefficient fails for an `n`-simplex in `ℝ^n`, even
with the observation point strictly interior. -/
theorem shields_vertex_edge_sharpness_general (n : ℕ) (hn : 3 ≤ n)
    (c : ℝ) (hc : c < ((n : ℝ) - 1) / 2) :
    ∃ V : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ V ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior (convexHull ℝ (Set.range V)) ∧
      c * radiusSum V 0 < faceDistanceSum V 0 2 := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hT := axis_norm_pos n hn0
  have hC := errorConstant_pos n hn0
  by_cases hcp : 0 < c
  · let δ : ℝ := (((n : ℝ) - 1) / 2 - c) * ((n : ℝ) * ‖axis n‖)
    have hδ : 0 < δ := mul_pos (sub_pos.mpr hc) (mul_pos hnR hT)
    obtain ⟨ε, hε, hεsmall⟩ := exists_between (div_pos hδ (mul_pos hcp hC))
    refine ⟨configuration n ε, configuration_affineIndependent n hn0 ε hε,
      zero_interior n hn0 ε hε, ?_⟩
    have hsmall := (lt_div_iff₀ (mul_pos hcp hC)).mp hεsmall
    have hR := mul_le_mul_of_nonneg_left (radius_upper n ε hε) hcp.le
    have hD := edges_lower n hn0 ε
    dsimp [δ] at hsmall
    nlinarith
  · refine ⟨configuration n 1, configuration_affineIndependent n hn0 1 (by norm_num),
      zero_interior n hn0 1 (by norm_num), ?_⟩
    have hD := edges_lower n hn0 1
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hcp)
      (radiusSum_nonneg (configuration n 1) 0)
    have hnR3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm1 : 0 < (n : ℝ) - 1 := by linarith
    have hprod : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 * ‖axis n‖ := by positivity
    linarith

def VertexEdgeBoundGeneral (n : ℕ) (c : ℝ) : Prop :=
  ∀ (V : Fin (n + 1) → EuclideanSpace ℝ (Fin n)), AffineIndependent ℝ V →
    ∀ P, Encloses V P → faceDistanceSum V P 2 ≤ c * radiusSum V P

theorem vertex_edge_bound_general_iff (n : ℕ) (hn : 3 ≤ n) (c : ℝ) :
    VertexEdgeBoundGeneral n c ↔ ((n : ℝ) - 1) / 2 ≤ c := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨V, hV, hP, hbad⟩ :=
      shields_vertex_edge_sharpness_general n hn c (lt_of_not_ge hc)
    exact (not_lt_of_ge (h V hV 0 (interior_subset hP))) hbad
  · intro hc V hV P hP
    exact (shields_simplex_vertex_edge n hn V hV P hP).le.trans
      (mul_le_mul_of_nonneg_right hc (radiusSum_nonneg V P))

end ShieldsKazarinoff
