module

public import ShieldsKazarinoff.TransferCoplanar
public import ShieldsKazarinoff.TransferCentroid

/-!
# First variation of the closed-face ratio

Barycentric weights give feasible two-sided vertex variations.
The face derivative gives the interior and fixed-plane equations.
-/

@[expose] public section

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff

def closedRatio (V : Config) : ℝ := closedFaceSum V 0 / vertexSum V 0

def NormalizedMaximum (V : Config) : Prop :=
  V ∈ normalizedCarrier ∧ ∀ W ∈ normalizedCarrier,
    closedFaceSum W 0 ≤ closedFaceSum V 0

def InteriorFirstVariation (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ) : Prop :=
  ∀ j (U : E3), c / ‖V j‖ * ⟪V j, U⟫ =
    ∑ i, (p i).coeff j * ⟪(p i).normal, U⟫

/-- Base perturbations lie in a fixed plane; the apex perturbation is
unrestricted.  The base-face projection has height and normal zero, so its
inclusion in the sum does not change the three-side-face derivative. -/
def FacetFirstVariation (V : Config) (a : Fin 4) (E : Submodule ℝ E3)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ) : Prop :=
  ∀ j (U : E3), (j = a ∨ U ∈ E) →
    c / ‖V j‖ * ⟪V j, U⟫ =
      ∑ i, (p i).coeff j * ⟪(p i).normal, U⟫

/-- The normalized global maximum controls the ratio on every enclosing
configuration, including configurations of zero total radius. -/
theorem NormalizedMaximum.ratio (V : Config) (hV : NormalizedMaximum V) :
    IsMaxOn closedRatio {W : Config | (0 : E3) ∈ carrier W} V := by
  intro W hW
  change closedRatio W ≤ closedRatio V
  by_cases hR : vertexSum W 0 = 0
  · simp only [closedRatio, hR, div_zero, hV.1.2, div_one]
    exact closedFaceSum_nonneg _ _
  · have hRpos : 0 < vertexSum W 0 :=
      lt_of_le_of_ne (vertexSum_nonneg W 0) (Ne.symm hR)
    let U := rescaleConfig (vertexSum W 0)⁻¹ 0 W
    have hU : U ∈ normalizedCarrier := normalize_mem W 0 hW hRpos
    have hmax := hV.2 U hU
    have hscale := closedFaceSum_rescale (vertexSum W 0)⁻¹
      (inv_nonneg.mpr hRpos.le) 0 0 W
    have hUeq : closedFaceSum U 0 = closedRatio W := by
      simpa [U, closedRatio, div_eq_mul_inv, mul_comm] using hscale
    simpa only [hUeq, closedRatio, hV.1.2, div_one] using hmax

theorem interior_not_closedFace (V : Config) (hV : Nondegenerate V)
    (hI : InteriorAtZero V) (i : Fin 4) : (0 : E3) ∉ closedFace V i := by
  obtain ⟨w, hw, hws, hwV⟩ := hI
  intro hzero
  obtain ⟨q, hq, hqs, hqi, hqV⟩ := closedFace_barycentric hzero
  have hwq : w = q := barycentric_unique hV hws hqs (hwV.trans hqV.symm)
  have hwi := hw i
  rw [hwq, hqi] at hwi
  exact (lt_irrefl 0) hwi

theorem interior_height_pos (V : Config) (hV : Nondegenerate V)
    (hI : InteriorAtZero V) (i : Fin 4) (p : FaceProjection V i) :
    0 < p.height := by
  rw [p.height_eq]
  exact ((isCompact_closedFace V i).isClosed.notMem_iff_infDist_pos
    (closedFace_nonempty V i)).mp (interior_not_closedFace V hV hI i)

theorem interior_vertex_ne_zero (V : Config) (hV : Nondegenerate V)
    (hI : InteriorAtZero V) (j : Fin 4) : V j ≠ 0 := by
  obtain ⟨i, hij⟩ := exists_ne j
  intro hj
  have hmem := vertex_mem_closedFace V (Ne.symm hij)
  rw [hj] at hmem
  exact interior_not_closedFace V hV hI i hmem

/-- The scalar radial equation is obtained by applying first variation in
the radial direction.  All zero-coefficient terms disappear separately. -/
theorem radial_of_interior_firstVariation (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hr : ∀ j, V j ≠ 0) (hp : ∀ i, 0 < (p i).height)
    (hvar : InteriorFirstVariation V p c) :
    ∀ j, c * ‖V j‖ = ∑ i, (p i).coeff j * (p i).height := by
  intro j
  have h := hvar j (V j)
  rw [real_inner_self_eq_norm_sq] at h
  have hs : ∀ i,
      (p i).coeff j * ⟪(p i).normal, V j⟫ =
        (p i).coeff j * (p i).height := by
    intro i
    by_cases hz : (p i).coeff j = 0
    · simp [hz]
    · rw [(p i).normal_inner_eq_of_pos (hp i)
        (lt_of_le_of_ne ((p i).nonneg j) (Ne.symm hz))]
  simp_rw [hs] at h
  have hrj : ‖V j‖ ≠ 0 := norm_ne_zero_iff.mpr (hr j)
  have hleft : c / ‖V j‖ * ‖V j‖ ^ 2 = c * ‖V j‖ := by
    field_simp [hrj] <;> ring
  rwa [hleft] at h

/-- Every extra zero decreases the vertex radius; this proof uses only the
first variation in the direction of the corresponding edge. -/
theorem zero_entry_inner_nonneg (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc : 0 < c) (hr : ∀ j, V j ≠ 0) (hp : ∀ i, 0 < (p i).height)
    (hvar : InteriorFirstVariation V p c)
    {i j : Fin 4} (hij : i ≠ j) (hzero : (p i).coeff j = 0) :
    0 ≤ ⟪V j, V i - V j⟫ := by
  have hsum : 0 ≤ ∑ k, (p k).coeff j * ⟪(p k).normal, V i - V j⟫ := by
    apply Finset.sum_nonneg
    intro k _
    by_cases hki : k = i
    · subst k
      simp [hzero]
    by_cases hkj : k = j
    · subst k
      simp [(p j).diagonal]
    by_cases hq : (p k).coeff j = 0
    · simp [hq]
    have hqpos : 0 < (p k).coeff j :=
      lt_of_le_of_ne ((p k).nonneg j) (Ne.symm hq)
    have heq := (p k).normal_inner_eq_of_pos (hp k) hqpos
    have hle := (p k).normal_inner_lower (hp k) (Ne.symm hki)
    rw [inner_sub_right, heq]
    exact mul_nonneg ((p k).nonneg j) (sub_nonneg.mpr hle)
  rw [← hvar j (V i - V j)] at hsum
  exact nonneg_of_mul_nonneg_right hsum
    (div_pos hc (norm_pos_iff.mpr (hr j)))

theorem zero_entry_radius_decreases (V : Config) (hV : Nondegenerate V)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc : 0 < c) (hr : ∀ j, V j ≠ 0) (hp : ∀ i, 0 < (p i).height)
    (hvar : InteriorFirstVariation V p c)
    {i j : Fin 4} (hij : i ≠ j) (hzero : (p i).coeff j = 0) :
    ‖V j‖ < ‖V i‖ := by
  exact norm_lt_of_inner_sub_nonneg (V i) (V j)
    (fun h => hij (hV.injective h))
    (zero_entry_inner_nonneg V p c hc hr hp hvar hij hzero)

/-! ## Explicit feasible one-vertex variations -/

def variationDirection (j : Fin 4) (U : E3) : Config := Pi.single j U
def variationPath (V : Config) (j : Fin 4) (U : E3) (t : ℝ) : Config :=
  V + t • variationDirection j U

@[simp] lemma variationPath_zero (V : Config) (j : Fin 4) (U : E3) :
    variationPath V j U 0 = V := by simp [variationPath]

lemma variationPath_hasDerivAt (V : Config) (j : Fin 4) (U : E3) :
    HasDerivAt (variationPath V j U) (variationDirection j U) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [variationPath, Pi.add_apply, Pi.smul_apply, one_smul, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).smul_const (variationDirection j U i)).const_add (V i))

def variationCoefficients (V : Config) (hV : Nondegenerate V) (U : E3) : Fin 4 → ℝ :=
  fun i => (tetraCoord V hV i).linear U

lemma variationCoefficients_eq (V : Config) (hV : Nondegenerate V) (U : E3) (i : Fin 4) :
    variationCoefficients V hV U i = tetraCoord V hV i U - tetraCoord V hV i 0 := by
  have h := (tetraCoord V hV i).linear_apply_vsub U 0
  simpa [variationCoefficients] using h

lemma variationCoefficients_sum (V : Config) (hV : Nondegenerate V) (U : E3) :
    (∑ i, variationCoefficients V hV U i) = 0 := by
  simp_rw [variationCoefficients_eq]
  have hU : (∑ i, tetraCoord V hV i U) = 1 :=
    (tetraBasis V hV).sum_coord_apply_eq_one U
  have h0 : (∑ i, tetraCoord V hV i 0) = 1 :=
    (tetraBasis V hV).sum_coord_apply_eq_one 0
  rw [Finset.sum_sub_distrib, hU, h0, sub_self]

lemma variationCoefficients_combination (V : Config) (hV : Nondegenerate V) (U : E3) :
    (∑ i, variationCoefficients V hV U i • V i) = U := by
  simp_rw [variationCoefficients_eq, sub_smul]
  rw [Finset.sum_sub_distrib]
  have hU := (tetraBasis V hV).linear_combination_coord_eq_self U
  have h0 := (tetraBasis V hV).linear_combination_coord_eq_self (0 : E3)
  simpa only [tetraBasis_apply, tetraCoord, sub_zero] using congrArg₂ (· - ·) hU h0

def variationWeights (w α : Fin 4 → ℝ) (j : Fin 4) (t : ℝ) (k : Fin 4) : ℝ :=
  w k - (t * w j / (1 + t * α j)) * α k

lemma variationWeights_sum (w α : Fin 4 → ℝ) (j : Fin 4)
    (hws : (∑ k, w k) = 1) (hαs : (∑ k, α k) = 0) (t : ℝ) :
    (∑ k, variationWeights w α j t k) = 1 := by
  simp only [variationWeights, Finset.sum_sub_distrib, ← Finset.mul_sum, hws, hαs,
    mul_zero, sub_zero]

lemma variationWeights_zero (w α : Fin 4 → ℝ) (j k : Fin 4)
    (hk : w k = 0) (h : w j = 0 ∨ α k = 0) (t : ℝ) :
    variationWeights w α j t k = 0 := by
  rcases h with hj | hα
  · simp [variationWeights, hk, hj]
  · simp [variationWeights, hk, hα]

lemma variationWeights_combination (V : Config) (w α : Fin 4 → ℝ) (j : Fin 4) (U : E3)
    (hwV : (∑ k, w k • V k) = 0) (hαV : (∑ k, α k • V k) = U)
    (t : ℝ) (hden : 1 + t * α j ≠ 0) :
    (∑ k, variationWeights w α j t k • variationPath V j U t k) = 0 := by
  let r : ℝ := t * w j / (1 + t * α j)
  have hbase : (∑ k, variationWeights w α j t k • V k) = -r • U := by
    simp only [variationWeights, sub_smul, mul_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hwV, hαV, zero_sub]
    simp [r]
  have hcoefficient : t * variationWeights w α j t j = r := by
    dsimp [variationWeights, r]
    field_simp [hden]
    <;> ring
  have hsplit : (∑ k, variationWeights w α j t k • variationPath V j U t k) =
      (∑ k, variationWeights w α j t k • V k) +
        (t * variationWeights w α j t j) • U := by
    simp only [variationPath, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [variationDirection, mul_comm]
    · intro k _ hkj
      simp [variationDirection, Pi.single_apply, hkj]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  rw [hsplit, hbase, hcoefficient]
  module

/-- A finite collection of explicit rational weights proves feasibility in
a two-sided neighborhood of zero. Zero original weights remain exactly zero. -/
lemma variation_eventually_feasible (V : Config) (w α : Fin 4 → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hws : (∑ k, w k) = 1) (hwV : (∑ k, w k • V k) = 0)
    (j : Fin 4) (U : E3) (hαs : (∑ k, α k) = 0) (hαV : (∑ k, α k • V k) = U)
    (hzero : ∀ k, w k = 0 → w j = 0 ∨ α k = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (0 : E3) ∈ carrier (variationPath V j U t) ∧
      ∀ k, w k = 0 → (0 : E3) ∈ closedFace (variationPath V j U t) k := by
  have hden : ∀ᶠ t in 𝓝 (0 : ℝ), 1 + t * α j ≠ 0 := by
    apply (show ContinuousAt (fun t : ℝ => 1 + t * α j) 0 by fun_prop).eventually_ne
    norm_num
  have hnonneg : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ variationWeights w α j t k := by
    intro k
    by_cases hk : w k = 0
    · exact Filter.Eventually.of_forall fun t => by
        simpa only [variationWeights_zero w α j k hk (hzero k hk) t]
          using (le_refl (0 : ℝ))
    · have hkp : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hk)
      have hc : ContinuousAt (fun t : ℝ => variationWeights w α j t k) 0 := by
        dsimp [variationWeights]
        fun_prop (disch := norm_num)
      have ht : Filter.Tendsto (fun t : ℝ => variationWeights w α j t k)
          (𝓝 0) (𝓝 (w k)) := by simpa [variationWeights] using hc.tendsto
      exact (Filter.Tendsto.eventually_const_lt hkp ht).mono fun t ht => ht.le
  filter_upwards [hden, Filter.eventually_all.mpr hnonneg] with t ht hweights
  have hs := variationWeights_sum w α j hws hαs t
  have hv := variationWeights_combination V w α j U hwV hαV t ht
  refine ⟨?_, ?_⟩
  · have hm := mem_carrier_of_barycentric (variationPath V j U t)
      (variationWeights w α j t) hweights hs
    simpa only [hv] using hm
  · intro k hk
    have hm := mem_closedFace_of_barycentric (variationPath V j U t) k
      (variationWeights w α j t) hweights hs
      (variationWeights_zero w α j k hk (hzero k hk) t)
    simpa only [hv] using hm

lemma norm_line_hasDerivAt (A U : E3) (hA : A ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖A + t • U‖) (⟪A, U⟫ / ‖A‖) 0 := by
  have hv : HasDerivAt (fun t : ℝ => A + t • U) U 0 := by
    simpa only [zero_add, one_smul, id_eq] using (hasDerivAt_const (0 : ℝ) A).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const U)
  have hsq := hv.norm_sq
  have hs := hsq.sqrt (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hA))
  have heq : (fun t : ℝ => Real.sqrt (‖A + t • U‖ ^ 2)) =
      (fun t : ℝ => ‖A + t • U‖) := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hs
  apply hs.congr_deriv
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg A)]
  field_simp [norm_ne_zero_iff.mpr hA]
  <;> ring

lemma vertexSum_path_hasDerivAt (V : Config) (j : Fin 4) (U : E3) (hj : V j ≠ 0) :
    HasDerivAt (fun t => vertexSum (variationPath V j U t) 0)
      (⟪V j, U⟫ / ‖V j‖) 0 := by
  have hd (k : Fin 4) : HasDerivAt
      (fun t : ℝ => dist (0 : E3) (variationPath V j U t k))
      (if k = j then ⟪V j, U⟫ / ‖V j‖ else 0) 0 := by
    by_cases hk : k = j
    · subst k
      simpa [variationPath, variationDirection] using norm_line_hasDerivAt (V j) U hj
    · simpa [variationPath, variationDirection, Pi.single_apply, hk] using
        hasDerivAt_const (0 : ℝ) ‖V k‖
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun k _ => hd k)
  simpa [vertexSum] using h

lemma faceVariation_direction {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (j : Fin 4) (U : E3) :
    faceVariation p (variationDirection j U) = p.coeff j * ⟪p.normal, U⟫ := by
  rw [faceVariation_apply, Finset.sum_eq_single j]
  · simp [variationDirection]
  · intro k _ hkj
    simp [variationDirection, Pi.single_apply, hkj]
  · intro h
    exact (h (Finset.mem_univ j)).elim

lemma stationary_path_equation (V : Config) (hV : Nondegenerate V)
    (hmax : NormalizedMaximum V) (p : (i : Fin 4) → FaceProjection V i)
    (j : Fin 4) (U : E3) (hj : V j ≠ 0)
    (hfeasible : ∀ᶠ t in 𝓝 (0 : ℝ), (0 : E3) ∈ carrier (variationPath V j U t))
    (hfaces : ∀ i, 0 < (p i).height ∨ ((p i).height = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Metric.infDist 0 (closedFace (variationPath V j U t) i) = 0)) :
    closedRatio V / ‖V j‖ * ⟪V j, U⟫ =
      ∑ i, (p i).coeff j * ⟪(p i).normal, U⟫ := by
  have hpath := variationPath_hasDerivAt V j U
  have hd (i : Fin 4) : HasDerivAt
      (fun t => Metric.infDist 0 (closedFace (variationPath V j U t) i))
      ((p i).coeff j * ⟪(p i).normal, U⟫) 0 := by
    rcases hfaces i with hp | ⟨hz, hevent⟩
    · have h := (face_infDist_hasFDerivAt hV (p i) hp).comp_hasDerivAt_of_eq (0 : ℝ) hpath
        (variationPath_zero V j U).symm
      simpa only [Function.comp_def, faceVariation_direction] using h
    · have h := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hevent
      simpa [FaceProjection.normal, hz] using h
  have hH := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun i _ => hd i)
  change HasDerivAt (fun t => closedFaceSum (variationPath V j U t) 0)
    (∑ i, (p i).coeff j * ⟪(p i).normal, U⟫) 0 at hH
  have hR := vertexSum_path_hasDerivAt V j U hj
  have hunit : vertexSum V 0 = 1 := hmax.1.2
  have hlocal : IsLocalMax (fun t => closedRatio (variationPath V j U t)) 0 := by
    filter_upwards [hfeasible] with t ht
    simpa only [variationPath_zero] using
      (isMaxOn_iff.mp (NormalizedMaximum.ratio V hmax)) (variationPath V j U t) ht
  have hquot := hH.fun_div hR (by simp [hunit])
  have hzero := hlocal.hasDerivAt_eq_zero hquot
  simp only [variationPath_zero, hunit, mul_one, one_pow, div_one] at hzero
  dsimp [closedRatio]
  rw [hunit, div_one]
  calc
    _ = closedFaceSum V 0 * (⟪V j, U⟫ / ‖V j‖) := by ring
    _ = _ := by linarith only [hzero]

lemma stationarity_coord_zero (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hws : (∑ i, w i) = 1) (hwV : (∑ i, w i • V i) = 0)
    (i : Fin 4) : tetraCoord V hV i 0 = w i := by
  have h := tetraCoord_combination V hV w hws i
  change tetraCoord V hV i (∑ k, w k • V k) = w i at h
  rwa [hwV] at h

lemma stationarity_height_pos_of_weight (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hws : (∑ j, w j) = 1) (hwV : (∑ j, w j • V j) = 0)
    (i : Fin 4) (hi : 0 < w i) (p : FaceProjection V i) : 0 < p.height := by
  have hnot : (0 : E3) ∉ closedFace V i := by
    intro hzero
    obtain ⟨q, hq, hqs, hqi, hqV⟩ := closedFace_barycentric hzero
    have he := barycentric_unique hV hws hqs (hwV.trans hqV.symm)
    have hw := congrFun he i
    rw [hqi] at hw
    linarith only [hi, hw]
  rw [p.height_eq]
  exact ((isCompact_closedFace V i).isClosed.notMem_iff_infDist_pos
    (closedFace_nonempty V i)).mp hnot

/-- Derive unrestricted first variation at an interior maximum.

Positive barycentric weights stay positive along the explicit rational
variation. Sum T01's derivatives, differentiate the quotient, and apply
Fermat's theorem. The strict upper bound `c<1` uses the face-average bound
proved in `TransferCentroid`.
-/
theorem first_variation_interior (V : Config) (hV : Nondegenerate V)
    (hI : InteriorAtZero V) (hmax : NormalizedMaximum V)
    (p : (i : Fin 4) → FaceProjection V i) :
    0 < closedRatio V ∧ closedRatio V < 1 ∧
      InteriorFirstVariation V p (closedRatio V) := by
  have hheight := interior_height_pos V hV hI
  have hvertex := interior_vertex_ne_zero V hV hI
  have hH : 0 < closedFaceSum V 0 := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    rw [← (p i).height_eq]
    exact hheight i (p i)
  have hstrict := closedFaceSum_lt_vertexSum V hV
  refine ⟨?_, ?_, ?_⟩
  · simpa [closedRatio, hmax.1.2] using hH
  · simpa [closedRatio, hmax.1.2] using hstrict
  · intro j U
    obtain ⟨w, hw, hws, hwV⟩ := hI
    let α := variationCoefficients V hV U
    have hfeasible := variation_eventually_feasible V w α
      (fun k => (hw k).le) hws hwV j U
      (variationCoefficients_sum V hV U)
      (variationCoefficients_combination V hV U)
      (fun k hk => False.elim ((ne_of_gt (hw k)) hk))
    exact stationary_path_equation V hV hmax p j U (hvertex j)
      (hfeasible.mono fun t ht => ht.1)
      (fun i => Or.inl (hheight i (p i)))

/-- Fixed-plane first variation for a facet maximum, including the exact
subspace used for allowed perturbations.  The base distance stays zero.

The subspace is the kernel of the apex barycentric coordinate's linear
part. The same explicit variation preserves the zero apex weight, so the
base distance vanishes near zero. Apply T01 to the three positive side
distances and Fermat's theorem to the ratio.
-/
theorem first_variation_facet (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hwa : w a = 0)
    (hw : ∀ j, j ≠ a → 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0) (hmax : NormalizedMaximum V)
    (p : (i : Fin 4) → FaceProjection V i) :
    ∃ E : Submodule ℝ E3,
      (∀ j, j ≠ a → V j ∈ E) ∧ V a ∉ E ∧
      0 < closedRatio V ∧ closedRatio V < 1 ∧
      FacetFirstVariation V a E p (closedRatio V) := by
  classical
  have hwn : ∀ j, 0 ≤ w j := by
    intro j
    by_cases hja : j = a
    · simpa [hja, hwa]
    · exact (hw j hja).le
  have hvertex : ∀ j, V j ≠ 0 := by
    intro j hj
    let q : Fin 4 → ℝ := fun k => if k = j then 1 else 0
    have hqs : (∑ k, q k) = 1 := by simp [q]
    have hqV : (∑ k, q k • V k) = 0 := by simp [q, hj]
    have he : w = q := barycentric_unique hV hws hqs (hwV.trans hqV.symm)
    obtain ⟨k, hka, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt a j (by norm_num)
    have hk := hw k hka
    have hz := congrFun he k
    simp only [q, ite_eq_right hkj] at hz
    linarith only [hk, hz]
  have hcoord0 : tetraCoord V hV a 0 = 0 := by
    rw [stationarity_coord_zero V hV w hws hwV, hwa]
  have hlinear (U : E3) : (tetraCoord V hV a).linear U = tetraCoord V hV a U := by
    have h := variationCoefficients_eq V hV U a
    change (tetraCoord V hV a).linear U = tetraCoord V hV a U - tetraCoord V hV a 0 at h
    simpa only [hcoord0, sub_zero] using h
  let E : Submodule ℝ E3 := LinearMap.ker (tetraCoord V hV a).linear
  have hbase : ∀ j, j ≠ a → V j ∈ E := by
    intro j hja
    change (tetraCoord V hV a).linear (V j) = 0
    rw [hlinear, tetraCoord_vertex_other V hV a j hja]
  have hapex : V a ∉ E := by
    intro h
    change (tetraCoord V hV a).linear (V a) = 0 at h
    rw [hlinear, tetraCoord_vertex_same] at h
    norm_num at h
  have hbase_mem : (0 : E3) ∈ closedFace V a := by
    have hm := mem_closedFace_of_barycentric V a w hwn hws hwa
    simpa only [hwV] using hm
  have hbase_height : (p a).height = 0 := by
    rw [(p a).height_eq, Metric.infDist_zero_of_mem hbase_mem]
  have hside : ∀ i, i ≠ a → 0 < (p i).height :=
    fun i hi => stationarity_height_pos_of_weight V hV w hws hwV i (hw i hi) (p i)
  have hH : 0 < closedFaceSum V 0 := by
    obtain ⟨i, hi⟩ := exists_ne a
    have hle : Metric.infDist 0 (closedFace V i) ≤ closedFaceSum V 0 :=
      Finset.single_le_sum (fun _ _ => Metric.infDist_nonneg) (Finset.mem_univ i)
    rw [← (p i).height_eq] at hle
    exact lt_of_lt_of_le (hside i hi) hle
  have hstrict := closedFaceSum_lt_vertexSum V hV
  refine ⟨E, hbase, hapex, ?_, ?_, ?_⟩
  · simpa [closedRatio, hmax.1.2] using hH
  · simpa [closedRatio, hmax.1.2] using hstrict
  · intro j U hallowed
    let α := variationCoefficients V hV U
    have hzero : ∀ k, w k = 0 → w j = 0 ∨ α k = 0 := by
      intro k hk
      by_cases hja : j = a
      · left
        simpa [hja] using hwa
      · have hU : U ∈ E := hallowed.resolve_left hja
        have hka : k = a := by
          by_contra hka
          have hpos := hw k hka
          linarith only [hpos, hk]
        right
        subst k
        change (tetraCoord V hV a).linear U = 0 at hU
        exact hU
    have hfeasible := variation_eventually_feasible V w α hwn hws hwV j U
      (variationCoefficients_sum V hV U)
      (variationCoefficients_combination V hV U) hzero
    apply stationary_path_equation V hV hmax p j U (hvertex j)
      (hfeasible.mono fun t ht => ht.1)
    intro i
    by_cases hia : i = a
    · subst i
      right
      refine ⟨hbase_height, ?_⟩
      exact hfeasible.mono fun t ht => Metric.infDist_zero_of_mem (ht.2 a hwa)
    · exact Or.inl (hside i hia)


end ShieldsKazarinoff
