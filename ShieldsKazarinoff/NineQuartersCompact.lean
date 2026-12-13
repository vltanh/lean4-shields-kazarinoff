module

public import ShieldsKazarinoff.OptimalEdgeFace
public import Mathlib.Topology.Order.Compact

/-!
# Compact normalized pair witnesses and the strict nine-quarters transfer

The compact set stores unit normals, normalized balancing weights and
heights, and feasible vectors indexed by `i < j`. Extending their norms
symmetrically gives the objective in `FiniteGeometry.pairSum`. The
pointwise strict normal inequality yields a uniform geometric gap.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.NineQuartersCompact
open FiniteGeometry

/-- Exactly the six unordered facet pairs, stored in increasing order. -/
abbrev PairIndex := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The tuple is `(normals, balancing weights, normalized heights, witnesses)`. -/
abbrev Data := (Fin 4 → E3) × (Fin 4 → ℝ) × (Fin 4 → ℝ) × (PairIndex → E3)

/-- Symmetric pair values obtained from six stored witness vectors. -/
def pairValues (z : PairIndex → E3) (i j : Fin 4) : ℝ :=
  if hij : i < j then ‖z ⟨(i, j), hij⟩‖
  else if hji : j < i then ‖z ⟨(j, i), hji⟩‖
  else 0

lemma pairValues_of_lt (z : PairIndex → E3) (i j : Fin 4) (hij : i < j) :
    pairValues z i j = ‖z ⟨(i, j), hij⟩‖ := by
  simp only [pairValues, dite_eq_left hij]

lemma pairValues_nonneg (z : PairIndex → E3) (i j : Fin 4) :
    0 ≤ pairValues z i j := by
  unfold pairValues
  split_ifs <;> positivity

lemma pairValues_symm (z : PairIndex → E3) (i j : Fin 4) :
    pairValues z i j = pairValues z j i := by
  by_cases hij : i < j
  · have hji : ¬j < i := not_lt_of_ge hij.le
    simp only [pairValues, dite_eq_left hij, dite_eq_right hji]
  · by_cases hji : j < i
    · simp only [pairValues, dite_eq_left hji, dite_eq_right hij]
    · simp only [pairValues, dite_eq_right hij, dite_eq_right hji]

/-- The objective counts the six stored vectors once each. -/
def objective (D : Data) : ℝ := pairSum (pairValues D.2.2.2)

/-- A closed, bounded set of normalized normal data and actual witnesses. -/
def K : Set Data :=
  {D | (∀ i, ‖D.1 i‖ = 1) ∧
    (∀ i, 0 ≤ D.2.1 i) ∧ (∑ i, D.2.1 i) = 1 ∧
    (∑ i, D.2.1 i • D.1 i) = 0 ∧
    (∀ i, 0 ≤ D.2.2.1 i) ∧ (∑ i, D.2.2.1 i) = 1 ∧
    (∀ e : PairIndex,
      D.2.2.1 e.1.1 ≤ ⟪D.1 e.1.1, D.2.2.2 e⟫ ∧
      D.2.2.1 e.1.2 ≤ ⟪D.1 e.1.2, D.2.2.2 e⟫) ∧
    (∀ e : PairIndex, ‖D.2.2.2 e‖ ≤ 3)}

private lemma isClosed_forall {ι X : Type*} [TopologicalSpace X]
    (p : ι → X → Prop) (hp : ∀ i, IsClosed {x | p i x}) :
    IsClosed {x | ∀ i, p i x} := by
  have heq : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter hp

theorem isClosed_K : IsClosed K := by
  have hu : IsClosed {D : Data | ∀ i, ‖D.1 i‖ = 1} :=
    isClosed_forall _ (fun i => isClosed_eq (by fun_prop) continuous_const)
  have ha : IsClosed {D : Data | ∀ i, 0 ≤ D.2.1 i} :=
    isClosed_forall _ (fun i => isClosed_le continuous_const (by fun_prop))
  have has : IsClosed {D : Data | (∑ i, D.2.1 i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hb : IsClosed {D : Data | (∑ i, D.2.1 i • D.1 i) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hh : IsClosed {D : Data | ∀ i, 0 ≤ D.2.2.1 i} :=
    isClosed_forall _ (fun i => isClosed_le continuous_const (by fun_prop))
  have hhs : IsClosed {D : Data | (∑ i, D.2.2.1 i) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hf : IsClosed {D : Data | ∀ e : PairIndex,
      D.2.2.1 e.1.1 ≤ ⟪D.1 e.1.1, D.2.2.2 e⟫ ∧
      D.2.2.1 e.1.2 ≤ ⟪D.1 e.1.2, D.2.2.2 e⟫} := by
    apply isClosed_forall
    intro e
    exact (isClosed_le (f := fun D : Data => D.2.2.1 e.1.1)
      (g := fun D : Data => ⟪D.1 e.1.1, D.2.2.2 e⟫) (by fun_prop) (by fun_prop)).inter
      (isClosed_le (f := fun D : Data => D.2.2.1 e.1.2)
        (g := fun D : Data => ⟪D.1 e.1.2, D.2.2.2 e⟫) (by fun_prop) (by fun_prop))
  have hz : IsClosed {D : Data | ∀ e : PairIndex, ‖D.2.2.2 e‖ ≤ 3} :=
    isClosed_forall _ (fun e => isClosed_le (by fun_prop) continuous_const)
  exact hu.inter (ha.inter (has.inter (hb.inter (hh.inter (hhs.inter (hf.inter hz))))))

theorem isCompact_K : IsCompact K := by
  let S : Set (Fin 4 → ℝ) := Set.Icc 0 1
  let A : Set Data := Metric.closedBall (0 : Fin 4 → E3) 1 ×ˢ
    (S ×ˢ (S ×ˢ Metric.closedBall (0 : PairIndex → E3) 3))
  have hS : IsCompact S := isCompact_Icc
  have hA : IsCompact A := (isCompact_closedBall _ _).prod
    (hS.prod (hS.prod (isCompact_closedBall _ _)))
  have mem_box (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) : w ∈ S := by
    refine ⟨hw, fun i => ?_⟩
    change w i ≤ 1
    calc
      w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      _ = 1 := hsum
  apply hA.of_isClosed_subset isClosed_K
  intro D hD
  obtain ⟨hu, ha, has, hb, hh, hhs, hf, hz⟩ := hD
  refine ⟨?_, mem_box _ ha has, mem_box _ hh hhs, ?_⟩
  · apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    simp only [Pi.zero_apply, dist_zero_right, hu i, le_refl]
  · apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 3)).mpr
    intro e
    simpa only [Pi.zero_apply, dist_zero_right] using hz e

lemma continuous_pairValues (i j : Fin 4) :
    Continuous (fun D : Data => pairValues D.2.2.2 i j) := by
  unfold pairValues
  split_ifs <;> fun_prop

theorem continuous_objective : Continuous objective := by
  unfold objective pairSum
  refine (continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ?_))).div_const 2
  by_cases hij : i ≠ j
  · simpa only [ite_eq_left hij] using continuous_pairValues i j
  · simpa only [ite_eq_right hij] using
      (continuous_const : Continuous (fun _ : Data => (0 : ℝ)))

/-- The unrestricted pointwise normal theorem expected from the strict
normal module. Feasibility is witnessed by actual vectors, not by an
empty-set distance convention. -/
def PointwiseStrict : Prop :=
  ∀ (u : Fin 4 → E3) (a h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ),
    (∀ i, ‖u i‖ = 1) →
    (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 → (∑ i, a i • u i) = 0 →
    (∀ i, 0 ≤ h i) → 0 < ∑ i, h i →
    (∀ i j, 0 ≤ q i j) → (∀ i j, q i j = q j i) →
    (∀ i j, i ≠ j → ∃ z : E3, ‖z‖ = q i j ∧
      h i ≤ ⟪u i, z⟫ ∧ h j ≤ ⟪u j, z⟫) →
    (9 / 4 : ℝ) * (∑ i, h i) < pairSum q

theorem objective_gt_nine_quarters (hstrict : PointwiseStrict)
    (D : Data) (hD : D ∈ K) : (9 / 4 : ℝ) < objective D := by
  obtain ⟨hu, ha, has, hb, hh, hhs, hf, hz⟩ := hD
  have hfeas : ∀ i j, i ≠ j → ∃ z : E3,
      ‖z‖ = pairValues D.2.2.2 i j ∧
      D.2.2.1 i ≤ ⟪D.1 i, z⟫ ∧ D.2.2.1 j ≤ ⟪D.1 j, z⟫ := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · refine ⟨D.2.2.2 ⟨(i, j), hij'⟩,
        (pairValues_of_lt _ i j hij').symm,
        (hf ⟨(i, j), hij'⟩).1, (hf ⟨(i, j), hij'⟩).2⟩
    · refine ⟨D.2.2.2 ⟨(j, i), hji'⟩, ?_,
        (hf ⟨(j, i), hji'⟩).2, (hf ⟨(j, i), hji'⟩).1⟩
      rw [pairValues_symm _ i j, pairValues_of_lt _ j i hji']
  have hbound := hstrict D.1 D.2.1 D.2.2.1 (pairValues D.2.2.2)
    hu ha has hb hh (by rw [hhs]; norm_num)
    (pairValues_nonneg _) (pairValues_symm _) hfeas
  simpa only [objective, hhs, mul_one] using hbound

/-- Compactness turns pointwise strictness into one uniform coefficient.
The standard compactness lemma covers `K = ∅` as well. Taking the minimum
with `5/2` gives the upper bound needed for the large-ratio branch of the
geometric transfer without requiring any particular element of `K`. -/
theorem exists_uniform_normalized_coefficient
    (hstrict : ∀ D ∈ K, (9 / 4 : ℝ) < objective D) :
    ∃ c : ℝ, (9 / 4 : ℝ) < c ∧ c ≤ 5 / 2 ∧
      ∀ D ∈ K, c ≤ objective D := by
  obtain ⟨m, hm, hmin⟩ := isCompact_K.exists_forall_le'
    continuous_objective.continuousOn hstrict
  refine ⟨min m (5 / 2), lt_min hm (by norm_num), min_le_right _ _, ?_⟩
  intro D hD
  exact (min_le_left _ _).trans (hmin D hD)

private lemma pairSum_congr_offDiagonal
    {f g : Fin 4 → Fin 4 → ℝ}
    (h : ∀ i j, i ≠ j → f i j = g i j) : pairSum f = pairSum g :=
  le_antisymm (pairSum_mono (fun i j hij => (h i j hij).le))
    (pairSum_mono (fun i j hij => (h i j hij).ge))

/-- A nonnegative symmetric pair value is bounded by the sum of all six. -/
private lemma pairIndex_value_le_pairSum (q : Fin 4 → Fin 4 → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hqs : ∀ i j, q i j = q j i)
    (e : PairIndex) : q e.1.1 e.1.2 ≤ pairSum q := by
  have h01 := hq 0 1
  have h02 := hq 0 2
  have h03 := hq 0 3
  have h12 := hq 1 2
  have h13 := hq 1 3
  have h23 := hq 2 3
  rw [pairSum_fin_four q hqs]
  rcases e with ⟨⟨i, j⟩, hij⟩
  dsimp only
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · change q 0 1 ≤ _
    linarith
  · change q 0 2 ≤ _
    linarith
  · change q 0 3 ≤ _
    linarith
  · change q 1 2 ≤ _
    linarith
  · change q 1 3 ≤ _
    linarith
  · change q 2 3 ≤ _
    linarith

/-- At the origin, the stored vectors are the normalized closest points of
the complementary closed edges. The total edge sum bounds each norm. -/
theorem exists_normalized_data_zero (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V)
    (hsmall : edgeDistanceSum V 0 / closedFaceSum V 0 ≤ 3) :
    ∃ D ∈ K, objective D = edgeDistanceSum V 0 / closedFaceSum V 0 := by
  let H : ℝ := closedFaceSum V 0
  have hH : 0 < H := closedFaceSum_pos V hV 0 hP
  obtain ⟨a, ha, has, hb⟩ := Facets.normal_enclosing V hV hP
  let h : Fin 4 → ℝ := fun i => Facets.height V i / H
  let z : PairIndex → E3 := fun e =>
    H⁻¹ • FacetRefinement.ridgePoint V e.1.1 e.1.2
  let D : Data := (Facets.normal V hV, a, h, z)
  have hh : ∀ i, 0 ≤ h i :=
    fun i => div_nonneg (Facets.height_nonneg V i) hH.le
  have hhs : (∑ i, h i) = 1 := by
    dsimp only [h]
    rw [← Finset.sum_div, Facets.sum_height_eq]
    exact div_self (ne_of_gt hH)
  have hn (e : PairIndex) :
      ‖z e‖ = Facets.ridgeDistance V e.1.1 e.1.2 / H := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hH),
      ← FacetRefinement.ridgePoint_norm, inv_mul_eq_div]
  have hf (e : PairIndex) :
      h e.1.1 ≤ ⟪Facets.normal V hV e.1.1, z e⟫ ∧
      h e.1.2 ≤ ⟪Facets.normal V hV e.1.2, z e⟫ := by
    obtain ⟨hi, hj⟩ := Facets.ridge_inner_lower V hV hP e.1.1 e.1.2
      (FacetRefinement.ridgePoint_mem V e.1.1 e.1.2)
    dsimp only [h, z]
    rw [inner_smul_right, inner_smul_right, inv_mul_eq_div, inv_mul_eq_div]
    exact ⟨div_le_div_of_nonneg_right hi hH.le,
      div_le_div_of_nonneg_right hj hH.le⟩
  have hz (e : PairIndex) : ‖z e‖ ≤ 3 := by
    rw [hn e]
    have hedge : Facets.ridgeDistance V e.1.1 e.1.2 ≤ edgeDistanceSum V 0 := by
      rw [← Facets.ridge_sum_eq_edge_sum]
      exact pairIndex_value_le_pairSum (Facets.ridgeDistance V)
        (fun _ _ => Metric.infDist_nonneg) (Facets.ridgeDistance_symm V) e
    exact (div_le_div_of_nonneg_right hedge hH.le).trans hsmall
  have hD : D ∈ K := by
    exact ⟨Facets.normal_unit V hV, ha, has, hb, hh, hhs, hf, hz⟩
  have hq (i j : Fin 4) (hij : i ≠ j) :
      pairValues z i j = Facets.ridgeDistance V i j / H := by
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · rw [pairValues_of_lt z i j hij']
      exact hn ⟨(i, j), hij'⟩
    · rw [pairValues_symm z i j, pairValues_of_lt z j i hji', hn]
      rw [Facets.ridgeDistance_symm V j i]
  refine ⟨D, hD, ?_⟩
  change pairSum (pairValues z) = edgeDistanceSum V 0 / H
  rw [pairSum_congr_offDiagonal hq,
    FacetRefinement.pairSum_div, Facets.ridge_sum_eq_edge_sum]

theorem geometric_bound_zero_of_compact_bound (c : ℝ) (hc : c ≤ 5 / 2)
    (hbound : ∀ D ∈ K, c ≤ objective D)
    (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V) :
    c * closedFaceSum V 0 ≤ edgeDistanceSum V 0 := by
  have hH : 0 < closedFaceSum V 0 := closedFaceSum_pos V hV 0 hP
  apply (le_div_iff₀ hH).mp
  by_cases hsmall : edgeDistanceSum V 0 / closedFaceSum V 0 ≤ 3
  · obtain ⟨D, hD, hobj⟩ := exists_normalized_data_zero V hV hP hsmall
    rw [← hobj]
    exact hbound D hD
  · have hlarge : 3 < edgeDistanceSum V 0 / closedFaceSum V 0 := lt_of_not_ge hsmall
    exact hc.trans ((by norm_num : (5 / 2 : ℝ) ≤ 3).trans hlarge.le)

/-- The uniform normalized coefficient transfers to actual closed edges
and facets at every point of every nondegenerate closed tetrahedron. -/
theorem universalBound_of_compact_bound (c : ℝ) (hc : c ≤ 5 / 2)
    (hbound : ∀ D ∈ K, c ≤ objective D) :
    OptimalEdgeFace.UniversalBound c := by
  intro V hV P hP
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := geometric_bound_zero_of_compact_bound c hc hbound W hW h0
  rw [← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.edgeDistanceSum_translate] at h
  exact h

/-- The only input is the pointwise strict normal theorem. Compactness,
normalization, bounded closest-edge witnesses and geometric transfer are
all supplied by this module. -/
theorem exists_uniform_coefficient (hstrict : PointwiseStrict) :
    ∃ c : ℝ, (9 / 4 : ℝ) < c ∧ c ≤ 5 / 2 ∧
      OptimalEdgeFace.UniversalBound c := by
  obtain ⟨c, hc, hcu, hbound⟩ := exists_uniform_normalized_coefficient
    (objective_gt_nine_quarters hstrict)
  exact ⟨c, hc, hcu, universalBound_of_compact_bound c hcu hbound⟩

theorem optimalCoefficient_gt_nine_quarters (hstrict : PointwiseStrict) :
    (9 / 4 : ℝ) < OptimalEdgeFace.optimalCoefficient := by
  obtain ⟨c, hc, hcu, hbound⟩ := exists_uniform_coefficient hstrict
  exact hc.trans_le ((OptimalEdgeFace.universalBound_iff_le_optimal c).mp hbound)

end ShieldsKazarinoff.NineQuartersCompact
