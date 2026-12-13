import ShieldsKazarinoff.TransferStationary

/-!
# Explicit support and stress algebra

Source-only draft.  These lemmas separate the finite algebra from the
derivation of first variation.  No stationary support conclusion is stored
as part of the projection data.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

namespace FaceProjection

lemma height_nonneg {V : Config} {i : Fin 4} (p : FaceProjection V i) :
    0 ≤ p.height := norm_nonneg _

lemma foot_zero_of_height_zero {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (h : p.height = 0) : p.foot = 0 := norm_eq_zero.mp h

lemma normal_zero_of_height_zero {V : Config} {i : Fin 4} (p : FaceProjection V i)
    (h : p.height = 0) : p.normal = 0 := by simp [normal, h]

lemma normal_inner_eq {V : Config} {i : Fin 4} (p : FaceProjection V i)
    {j : Fin 4} (hj : 0 < p.coeff j) : ⟪p.normal, V j⟫_ℝ = p.height := by
  by_cases hh : p.height = 0
  · rw [p.normal_zero_of_height_zero hh, inner_zero_left, hh]
  · exact p.normal_inner_eq_of_pos
      (lt_of_le_of_ne p.height_nonneg (Ne.symm hh)) hj

lemma normal_inner_ge {V : Config} {i : Fin 4} (p : FaceProjection V i)
    {j : Fin 4} (hji : j ≠ i) : p.height ≤ ⟪p.normal, V j⟫_ℝ := by
  by_cases hh : p.height = 0
  · rw [p.normal_zero_of_height_zero hh, inner_zero_left, hh]
  · exact p.normal_inner_lower
      (lt_of_le_of_ne p.height_nonneg (Ne.symm hh)) hji

end FaceProjection

def RadialVariation (V : Config) (p : (i : Fin 4) → FaceProjection V i) (c : ℝ) : Prop :=
  ∀ j, c * ‖V j‖ = ∑ i, (p i).coeff j * (p i).height

def ExtraZero {V : Config} (p : (i : Fin 4) → FaceProjection V i)
    (i j : Fin 4) : Prop := i ≠ j ∧ (p i).coeff j = 0

def TwoPositiveRows {V : Config} (p : (i : Fin 4) → FaceProjection V i) : Prop :=
  ∀ i, ∃ j k, j ≠ k ∧ 0 < (p i).coeff j ∧ 0 < (p i).coeff k

def TwoPositiveColumns {V : Config} (p : (i : Fin 4) → FaceProjection V i) : Prop :=
  ∀ j, ∃ i k, i ≠ k ∧ 0 < (p i).coeff j ∧ 0 < (p k).coeff j

lemma radial_of_directional_variation (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hr : ∀ j, V j ≠ 0)
    (hvar : ∀ j, c / ‖V j‖ * ⟪V j, V j⟫_ℝ =
      ∑ i, (p i).coeff j * ⟪(p i).normal, V j⟫_ℝ) : RadialVariation V p c := by
  intro j
  have h := hvar j
  rw [real_inner_self_eq_norm_sq] at h
  have hs : ∀ i, (p i).coeff j * ⟪(p i).normal, V j⟫_ℝ =
      (p i).coeff j * (p i).height := by
    intro i
    by_cases hz : (p i).coeff j = 0
    · simp [hz]
    · rw [(p i).normal_inner_eq
        (lt_of_le_of_ne ((p i).nonneg j) (Ne.symm hz))]
  simp_rw [hs] at h
  have hid : c / ‖V j‖ * ‖V j‖ ^ 2 = c * ‖V j‖ := by
    field_simp [norm_ne_zero_iff.mpr (hr j)] <;> ring
  rwa [hid] at h

lemma projection_rows_have_two_positive (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hr : ∀ j, V j ≠ 0) (hc : c < 1) (hrad : RadialVariation V p c) :
    TwoPositiveRows p := by
  classical
  intro i
  have hsome : ∃ j, 0 < (p i).coeff j := by
    by_contra h
    push_neg at h
    have hsum : (∑ j, (p i).coeff j) ≤ 0 := Finset.sum_nonpos fun j _ => h j
    rw [(p i).sum_eq_one] at hsum
    norm_num at hsum
  obtain ⟨j, hj⟩ := hsome
  by_contra htwo
  have hother : ∀ k, k ≠ j → (p i).coeff k = 0 := by
    intro k hkj
    apply le_antisymm _ ((p i).nonneg k)
    by_contra hk
    have hkpos : 0 < (p i).coeff k := lt_of_not_ge hk
    exact htwo ⟨j, k, Ne.symm hkj, hj, hkpos⟩
  have hsum : (∑ k, (p i).coeff k) = (p i).coeff j := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      exact hother k hkj
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hqj : (p i).coeff j = 1 := hsum.symm.trans (p i).sum_eq_one
  have hfoot : (p i).foot = V j := by
    change (∑ k, (p i).coeff k • V k) = V j
    rw [Finset.sum_eq_single j]
    · rw [hqj, one_smul]
    · intro k _ hkj
      rw [hother k hkj, zero_smul]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  have hheight : (p i).height = ‖V j‖ := congrArg norm hfoot
  exact radial_singleton_impossible (fun i j => (p i).coeff j)
    (fun i => (p i).height) (fun j => ‖V j‖) c
    (fun i => (p i).nonneg) (fun i => (p i).height_nonneg)
    (fun j => norm_pos_iff.mpr (hr j)) hc hrad i j hqj hheight

lemma positive_column_term (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc : 0 < c) (hr : ∀ j, V j ≠ 0) (hrad : RadialVariation V p c) (j : Fin 4) :
    ∃ i, 0 < (p i).coeff j ∧ 0 < (p i).height := by
  have hsum : 0 < ∑ i, (p i).coeff j * (p i).height := by
    rw [← hrad j]
    exact mul_pos hc (norm_pos_iff.mpr (hr j))
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => mul_nonneg ((p i).nonneg j) (p i).height_nonneg)).mp hsum
  exact ⟨i, pos_of_mul_pos_left hi (p i).height_nonneg,
    pos_of_mul_pos_right hi ((p i).nonneg j)⟩

/-- A column with unrestricted first variation cannot have a singleton
support, even when some other projection rows have height zero. -/
lemma full_variation_column_has_two_positive (V : Config) (hV : Nondegenerate V)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hr : ∀ j, V j ≠ 0)
    (hrad : RadialVariation V p c) (j : Fin 4)
    (hvar : ∀ U : E3, c / ‖V j‖ * ⟪V j, U⟫_ℝ =
      ∑ i, (p i).coeff j * ⟪(p i).normal, U⟫_ℝ) :
    ∃ i k, i ≠ k ∧ 0 < (p i).coeff j ∧ 0 < (p k).coeff j := by
  classical
  obtain ⟨i, hi, hheight⟩ := positive_column_term V p c hc0 hr hrad j
  by_contra htwo
  have hother : ∀ k, k ≠ i → (p k).coeff j = 0 := by
    intro k hki
    apply le_antisymm _ ((p k).nonneg j)
    by_contra hk
    exact htwo ⟨i, k, Ne.symm hki, hi, lt_of_not_ge hk⟩
  have hsum (U : E3) : (∑ k, (p k).coeff j * ⟪(p k).normal, U⟫_ℝ) =
      (p i).coeff j * ⟪(p i).normal, U⟫_ℝ := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      rw [hother k hki, zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hrad' : c * ‖V j‖ = (p i).coeff j * (p i).height := by
    rw [hrad j, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hother k hki, zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hn := hvar (p i).normal
  rw [hsum, real_inner_self_eq_norm_sq, (p i).normal_norm hheight,
    one_pow, mul_one, real_inner_comm (p i).normal (V j), (p i).normal_inner_eq hi] at hn
  have hnormj : ‖V j‖ ≠ 0 := norm_ne_zero_iff.mpr (hr j)
  have hn' : c * (p i).height = (p i).coeff j * ‖V j‖ := by
    field_simp [hnormj] at hn
    nlinarith only [hn]
  have hsq : c * ((p i).height ^ 2 - ‖V j‖ ^ 2) = 0 := by
    linear_combination (p i).height * hn' - ‖V j‖ * hrad'
  have hheightj : (p i).height = ‖V j‖ :=
    (sq_eq_sq₀ (p i).height_nonneg (norm_nonneg _)).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (ne_of_gt hc0)))
  have hfoot : (p i).foot = V j := by
    have hnorm := norm_sub_sq_real (p i).foot (V j)
    rw [(p i).inner_eq_of_pos hi] at hnorm
    change ‖(p i).foot - V j‖ ^ 2 =
      (p i).height ^ 2 - 2 * (p i).height ^ 2 + ‖V j‖ ^ 2 at hnorm
    rw [hheightj] at hnorm
    have hz : ‖(p i).foot - V j‖ = 0 := by nlinarith [norm_nonneg ((p i).foot - V j)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hcoeff : (p i).coeff = fun k => if k = j then 1 else 0 :=
    barycentric_unique hV (p i).sum_eq_one (by simp)
      (by simpa [FaceProjection.foot] using hfoot)
  have hqij : (p i).coeff j = 1 := by simpa using congrFun hcoeff j
  exact radial_singleton_impossible (fun i j => (p i).coeff j)
    (fun i => (p i).height) (fun j => ‖V j‖) c
    (fun i => (p i).nonneg) (fun i => (p i).height_nonneg)
    (fun j => norm_pos_iff.mpr (hr j)) hc1 hrad i j hqij hheightj

/-- Every linear relation is a scalar multiple of an enclosing barycentric
relation.  This replaces a separate matrix-rank theorem. -/
lemma kernel_generated_by_barycentric (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hws : (∑ i, w i) = 1) (hwV : (∑ i, w i • V i) = 0)
    (u : Fin 4 → ℝ) (huV : (∑ i, u i • V i) = 0) :
    ∀ j, u j = (∑ i, u i) * w j := by
  have hs : (∑ j, (u j - (∑ i, u i) * w j)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hws, mul_one, sub_self]
  have hcomb : (∑ j, (u j - (∑ i, u i) * w j) • V j) = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      huV, hwV, smul_zero, sub_zero]
  intro j
  exact sub_eq_zero.mp ((nondegenerate_iff V).mp hV _ hs hcomb j)

def crossStress {V : Config} (p : (i : Fin 4) → FaceProjection V i)
    (j k : Fin 4) : ℝ := ∑ i, (p i).coeff j * (p i).coeff k / (p i).height

lemma crossStress_symm {V : Config} (p : (i : Fin 4) → FaceProjection V i) (j k : Fin 4) :
    crossStress p j k = crossStress p k j := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

lemma crossStress_nonneg {V : Config} (p : (i : Fin 4) → FaceProjection V i) (j k : Fin 4) :
    0 ≤ crossStress p j k := by
  exact Finset.sum_nonneg fun i _ => div_nonneg
    (mul_nonneg ((p i).nonneg j) ((p i).nonneg k)) (p i).height_nonneg

lemma crossStress_pos_of_row {V : Config} (p : (i : Fin 4) → FaceProjection V i)
    (i j k : Fin 4) (hij : 0 < (p i).coeff j) (hik : 0 < (p i).coeff k)
    (hi : 0 < (p i).height) : 0 < crossStress p j k := by
  apply (div_pos (mul_pos hij hik) hi).trans_le
  exact Finset.single_le_sum (fun l _ => div_nonneg
    (mul_nonneg ((p l).nonneg j) ((p l).nonneg k)) (p l).height_nonneg)
    (Finset.mem_univ i)

lemma crossStress_combination (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (j : Fin 4) :
    (∑ k, crossStress p j k • V k) = ∑ i, (p i).coeff j • (p i).normal := by
  unfold crossStress
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hcoeff (k : Fin 4) : (p i).coeff j * (p i).coeff k / (p i).height =
      (p i).coeff j * (p i).height⁻¹ * (p i).coeff k := by ring
  simp_rw [hcoeff, mul_smul]
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  rfl

lemma vector_variation_of_directional (V : Config)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ) (j : Fin 4)
    (hvar : ∀ U : E3, c / ‖V j‖ * ⟪V j, U⟫_ℝ =
      ∑ i, (p i).coeff j * ⟪(p i).normal, U⟫_ℝ) :
    (∑ k, (crossStress p j k - if k = j then c / ‖V j‖ else 0) • V k) = 0 := by
  have hvec : (c / ‖V j‖) • V j = ∑ i, (p i).coeff j • (p i).normal := by
    apply ext_inner_right ℝ
    intro U
    simpa only [real_inner_smul_left, sum_inner] using hvar U
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, crossStress_combination]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact sub_eq_zero.mpr hvec.symm

lemma fin4_exhaust (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (a : Fin 4) :
    a = i ∨ a = j ∨ a = k ∨ a = l := by
  have hcard : ({i, j, k, l} : Finset (Fin 4)).card = Fintype.card (Fin 4) := by
    simp [hij, hik, hil, hjk, hjl, hkl]
  have hset : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp hcard
  have ha : a ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [hset]; exact Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ha

/-- Two positive entries in a four-entry row with zero diagonal allow at
most one additional zero.  The proof is a cardinality argument. -/
lemma matrix_extra_zero_outdegree (Q : Fin 4 → Fin 4 → ℝ)
    (hdiag : ∀ i, Q i i = 0)
    (hrows : ∀ i, ∃ j k, j ≠ k ∧ 0 < Q i j ∧ 0 < Q i k)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hQij : Q i j = 0) (hQik : Q i k = 0) : j = k := by
  by_contra hjk
  obtain ⟨a, b, hab, ha, hb⟩ := hrows i
  have hane (t : Fin 4) (ht : Q i t = 0) : a ≠ t := by
    intro hat
    rw [hat, ht] at ha
    exact (lt_irrefl 0) ha
  have hbi : b ≠ i := by intro h; rw [h, hdiag i] at hb; exact (lt_irrefl 0) hb
  have hbj : b ≠ j := by intro h; rw [h, hQij] at hb; exact (lt_irrefl 0) hb
  have hbk : b ≠ k := by intro h; rw [h, hQik] at hb; exact (lt_irrefl 0) hb
  rcases fin4_exhaust i j k a hij hik (Ne.symm (hane i (hdiag i))) hjk
      (Ne.symm (hane j hQij)) (Ne.symm (hane k hQik)) b with h | h | h | h
  · exact hbi h
  · exact hbj h
  · exact hbk h
  · exact hab h.symm

lemma extraZero_outdegree {V : Config} (p : (i : Fin 4) → FaceProjection V i)
    (hrows : TwoPositiveRows p) :
    ∀ ⦃i j k⦄, ExtraZero p i j → ExtraZero p i k → j = k := by
  intro i j k hij hik
  exact matrix_extra_zero_outdegree (fun i j => (p i).coeff j)
    (fun i => (p i).diagonal) hrows hij.1 hik.1 hij.2 hik.2

lemma extraZero_indegree {V : Config} (p : (i : Fin 4) → FaceProjection V i)
    (hcols : TwoPositiveColumns p) :
    ∀ ⦃i j k⦄, ExtraZero p i k → ExtraZero p j k → i = j := by
  intro i j k hik hjk
  exact matrix_extra_zero_outdegree (fun k i => (p i).coeff k)
    (fun i => (p i).diagonal) hcols (Ne.symm hik.1) (Ne.symm hjk.1) hik.2 hjk.2

def PairFirstVariation (V : Config) (p : (i : Fin 4) → FaceProjection V i) (c : ℝ) : Prop :=
  ∀ i j, ExtraZero p i j →
    c / ‖V j‖ * ⟪V j, V i - V j⟫_ℝ =
      ∑ k, (p k).coeff j * ⟪(p k).normal, V i - V j⟫_ℝ

lemma extraZero_decreases_radius (V : Config) (hV : Nondegenerate V)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc : 0 < c) (hr : ∀ j, V j ≠ 0) (hvar : PairFirstVariation V p c) :
    ∀ ⦃i j⦄, ExtraZero p i j → ‖V j‖ < ‖V i‖ := by
  intro i j hij
  have hsum : 0 ≤ ∑ k, (p k).coeff j * ⟪(p k).normal, V i - V j⟫_ℝ := by
    apply Finset.sum_nonneg
    intro k _
    by_cases hki : k = i
    · subst k
      simp [hij.2]
    by_cases hkj : k = j
    · subst k
      simp [(p j).diagonal]
    by_cases hq : (p k).coeff j = 0
    · simp [hq]
    have hqp : 0 < (p k).coeff j :=
      lt_of_le_of_ne ((p k).nonneg j) (Ne.symm hq)
    rw [inner_sub_right, (p k).normal_inner_eq hqp]
    exact mul_nonneg ((p k).nonneg j)
      (sub_nonneg.mpr ((p k).normal_inner_ge (Ne.symm hki)))
  rw [← hvar i j hij] at hsum
  have hinner : 0 ≤ ⟪V j, V i - V j⟫_ℝ :=
    nonneg_of_mul_nonneg_left hsum (div_pos hc (norm_pos_iff.mpr (hr j)))
  exact norm_lt_of_inner_sub_nonneg (V i) (V j)
    (fun h => hij.1 (hV.injective h)) hinner

lemma crossStress_zero_of_disjoint_extraZeros {V : Config}
    (p : (i : Fin 4) → FaceProjection V i) {i j k l : Fin 4}
    (hij : ExtraZero p i j) (hkl : ExtraZero p k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    crossStress p j l = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rcases fin4_exhaust i j k l hij.1 hik hil hjk hjl hkl.1 a with h | h | h | h
  · subst a
    simp [hij.2]
  · subst a
    simp [(p j).diagonal]
  · subst a
    simp [hkl.2]
  · subst a
    simp [(p l).diagonal]

lemma extraZeros_intersect_of_crossStress_pos {V : Config}
    (p : (i : Fin 4) → FaceProjection V i)
    (hpos : ∀ j k, j ≠ k → 0 < crossStress p j k) :
    ∀ ⦃i j k l⦄, ExtraZero p i j → ExtraZero p k l →
      i = k ∨ i = l ∨ j = k ∨ j = l := by
  intro i j k l hij hkl
  by_contra h
  push_neg at h
  obtain ⟨hik, hil, hjk, hjl⟩ := h
  have hz := crossStress_zero_of_disjoint_extraZeros p hij hkl hik hil hjk hjl
  have hp := hpos j l hjl
  rw [hz] at hp
  exact (lt_irrefl 0) hp

lemma interior_crossStress_pos (V : Config) (hV : Nondegenerate V)
    (w : Fin 4 → ℝ) (hw : ∀ j, 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hheight : ∀ i, 0 < (p i).height) (hrows : TwoPositiveRows p)
    (hvar : InteriorFirstVariation V p c) :
    ∀ j k, j ≠ k → 0 < crossStress p j k := by
  let M : Fin 4 → Fin 4 → ℝ := fun j k =>
    crossStress p j k - if k = j then c / ‖V j‖ else 0
  let t : Fin 4 → ℝ := fun j => ∑ k, M j k
  have hfactor (j k : Fin 4) : M j k = t j * w k :=
    kernel_generated_by_barycentric V hV w hws hwV (M j)
      (vector_variation_of_directional V p c j (hvar j)) k
  have hsymm (j k : Fin 4) : M j k = M k j := by
    by_cases hjk : j = k
    · subst k
      rfl
    · simp [M, hjk, Ne.symm hjk, crossStress_symm]
  obtain ⟨a, b, hab, ha, hb⟩ := hrows 0
  have hstart : 0 < t a * w b := by
    rw [← hfactor a b]
    simpa [M, Ne.symm hab] using crossStress_pos_of_row p 0 a b ha hb (hheight 0)
  have hta : 0 < t a := pos_of_mul_pos_left hstart (hw b).le
  have ht (j : Fin 4) : 0 < t j := by
    have heq : t j * w a = t a * w j := by
      rw [← hfactor j a, ← hfactor a j, hsymm]
    have hp : 0 < t j * w a := by rw [heq]; exact mul_pos hta (hw j)
    exact pos_of_mul_pos_left hp (hw a).le
  intro j k hjk
  have hp := mul_pos (ht j) (hw k)
  rw [← hfactor j k] at hp
  simpa [M, Ne.symm hjk] using hp

lemma mixed_crossStress_pos (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hwa : w a = 0)
    (hw : ∀ j, j ≠ a → 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hrows : TwoPositiveRows p) (i : Fin 4)
    (hia : 0 < (p i).coeff a) (hiheight : 0 < (p i).height)
    (hvar : ∀ U : E3, c / ‖V a‖ * ⟪V a, U⟫_ℝ =
      ∑ k, (p k).coeff a * ⟪(p k).normal, U⟫_ℝ) :
    ∀ j, j ≠ a → 0 < crossStress p j a := by
  let M : Fin 4 → ℝ := fun j =>
    crossStress p a j - if j = a then c / ‖V a‖ else 0
  let t : ℝ := ∑ j, M j
  have hfactor (j : Fin 4) : M j = t * w j :=
    kernel_generated_by_barycentric V hV w hws hwV M
      (vector_variation_of_directional V p c a hvar) j
  obtain ⟨j, k, hjk, hj, hk⟩ := hrows i
  have hsome : ∃ b, b ≠ a ∧ 0 < (p i).coeff b := by
    by_cases hja : j = a
    · exact ⟨k, fun hka => hjk (hja.trans hka.symm), hk⟩
    · exact ⟨j, hja, hj⟩
  obtain ⟨b, hba, hb⟩ := hsome
  have htb : 0 < t * w b := by
    rw [← hfactor b]
    simpa [M, hba] using crossStress_pos_of_row p i a b hia hb hiheight
  have ht : 0 < t := pos_of_mul_pos_left htb (hw b hba).le
  intro j hja
  have hpos : 0 < M j := by rw [hfactor j]; exact mul_pos ht (hw j hja)
  simpa [M, hja, crossStress_symm] using hpos

lemma extraZeros_intersect_of_mixedStress {V : Config}
    (p : (i : Fin 4) → FaceProjection V i) (a : Fin 4)
    (hfull : ∀ j, j ≠ a → 0 < (p a).coeff j)
    (hmixed : ∀ j, j ≠ a → 0 < crossStress p j a) :
    ∀ ⦃i j k l⦄, ExtraZero p i j → ExtraZero p k l →
      i = k ∨ i = l ∨ j = k ∨ j = l := by
  intro i j k l hij hkl
  by_contra h
  push_neg at h
  obtain ⟨hik, hil, hjk, hjl⟩ := h
  have hia : i ≠ a := by
    intro hi
    subst i
    have hp := hfull j (Ne.symm hij.1)
    rw [hij.2] at hp
    exact (lt_irrefl 0) hp
  have hka : k ≠ a := by
    intro hk
    subst k
    have hp := hfull l (Ne.symm hkl.1)
    rw [hkl.2] at hp
    exact (lt_irrefl 0) hp
  have hja_or_hla : a = j ∨ a = l := by
    rcases fin4_exhaust i j k l hij.1 hik hil hjk hjl hkl.1 a with h | h | h | h
    · exact (hia h.symm).elim
    · exact Or.inl h
    · exact (hka h.symm).elim
    · exact Or.inr h
  have hp : 0 < crossStress p j l := by
    rcases hja_or_hla with hja | hla
    · subst a
      rw [crossStress_symm]
      exact hmixed l (Ne.symm hjl)
    · subst a
      exact hmixed j hjl
  rw [crossStress_zero_of_disjoint_extraZeros p hij hkl hik hil hjk hjl] at hp
  exact (lt_irrefl 0) hp

lemma exists_third_fin4 (a b : Fin 4) : ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by
  have hcard : ({a, b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    by_cases hab : a = b <;> simp [hab]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨k, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hk⟩

lemma facet_weights_nonneg (a : Fin 4) (w : Fin 4 → ℝ)
    (hwa : w a = 0) (hw : ∀ j, j ≠ a → 0 < w j) : ∀ j, 0 ≤ w j := by
  intro j
  by_cases hja : j = a
  · simp [hja, hwa]
  · exact (hw j hja).le

lemma facet_vertex_ne_zero (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hw : ∀ j, j ≠ a → 0 < w j)
    (hws : (∑ j, w j) = 1) (hwV : (∑ j, w j • V j) = 0) :
    ∀ j, V j ≠ 0 := by
  classical
  intro j hj
  obtain ⟨k, hka, hkj⟩ := exists_third_fin4 a j
  have hcoeff : w = fun i => if i = j then 1 else 0 :=
    barycentric_unique hV hws (by simp) (by simpa [hj] using hwV)
  have hwk : w k = 0 := by simpa [hkj] using congrFun hcoeff k
  have hp := hw k hka
  rw [hwk] at hp
  exact (lt_irrefl 0) hp

lemma facet_projection_base_coeff (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hwa : w a = 0)
    (hw : ∀ j, j ≠ a → 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0) (p : FaceProjection V a) :
    p.coeff = w ∧ p.height = 0 := by
  have hmem := mem_closedFace_of_barycentric V a w
    (facet_weights_nonneg a w hwa hw) hws hwa
  rw [hwV] at hmem
  have hheight : p.height = 0 := by rw [p.height_eq, Metric.infDist_zero_of_mem hmem]
  have hfoot : p.foot = 0 := p.foot_zero_of_height_zero hheight
  exact ⟨barycentric_unique hV p.sum_eq_one hws (hfoot.trans hwV.symm), hheight⟩

lemma facet_projection_height_pos (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hwa : w a = 0)
    (hw : ∀ j, j ≠ a → 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0)
    (i : Fin 4) (hia : i ≠ a) (p : FaceProjection V i) : 0 < p.height := by
  have hnot : (0 : E3) ∉ closedFace V i := by
    intro hmem
    obtain ⟨q, _, hqs, hqi, hqV⟩ := closedFace_barycentric hmem
    have heq : w = q := barycentric_unique hV hws hqs (hwV.trans hqV.symm)
    have hp := hw i hia
    rw [heq, hqi] at hp
    exact (lt_irrefl 0) hp
  rw [p.height_eq]
  exact ((isCompact_closedFace V i).isClosed.notMem_iff_infDist_pos
    (closedFace_nonempty V i)).mp hnot

lemma facet_radial_variation (V : Config)
    (a : Fin 4) (E : Submodule ℝ E3) (hE : ∀ j, j ≠ a → V j ∈ E)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hr : ∀ j, V j ≠ 0) (hvar : FacetFirstVariation V a E p c) :
    RadialVariation V p c := by
  apply radial_of_directional_variation V p c hr
  intro j
  apply hvar j (V j)
  by_cases hja : j = a
  · exact Or.inl hja
  · exact Or.inr (hE j hja)

lemma facet_columns_have_two_positive (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hwa : w a = 0)
    (hw : ∀ j, j ≠ a → 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0)
    (E : Submodule ℝ E3) (hE : ∀ j, j ≠ a → V j ∈ E)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hr : ∀ j, V j ≠ 0)
    (hrad : RadialVariation V p c) (hvar : FacetFirstVariation V a E p c) :
    TwoPositiveColumns p := by
  obtain ⟨hbase, hheight⟩ := facet_projection_base_coeff V hV a w hwa hw hws hwV (p a)
  intro j
  by_cases hja : j = a
  · subst j
    exact full_variation_column_has_two_positive V hV p c hc0 hc1 hr hrad a
      (fun U => hvar a U (Or.inl rfl))
  · obtain ⟨i, hi, hih⟩ := positive_column_term V p c hc0 hr hrad j
    have hia : i ≠ a := by intro h; subst i; rw [hheight] at hih; exact (lt_irrefl 0) hih
    refine ⟨i, a, hia, hi, ?_⟩
    rw [hbase]
    exact hw j hja

lemma facet_pair_variation (V : Config)
    (a : Fin 4) (E : Submodule ℝ E3) (hE : ∀ j, j ≠ a → V j ∈ E)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hbase : ∀ j, j ≠ a → 0 < (p a).coeff j)
    (hvar : FacetFirstVariation V a E p c) : PairFirstVariation V p c := by
  intro i j hij
  apply hvar j (V i - V j)
  by_cases hja : j = a
  · exact Or.inl hja
  · have hia : i ≠ a := by
      intro h
      subst i
      have hp := hbase j hja
      rw [hij.2] at hp
      exact (lt_irrefl 0) hp
    exact Or.inr (E.sub_mem (hE i hia) (hE j hja))

end ShieldsKazarinoff
