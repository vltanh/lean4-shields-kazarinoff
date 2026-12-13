import ShieldsKazarinoff.ShieldsFacetBounds
import ShieldsKazarinoff.ShieldsFacetHeight

/-!
# A uniform 2.03 closed-edge / closed-face improvement

The proof uses the proved angular spectral inequality, a reciprocal
two-halfspace bound, two square-root chords, and an obtuse-normal argument.
It does not require the exact weighted angular maximum or a computer
optimization certificate. All final quantities are actual closed-set
distances. Source-only, uncompiled draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.FacetRefinement
open FiniteGeometry

lemma pair_cauchy (w c : Fin 4 → Fin 4 → ℝ)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hc : ∀ i j, i ≠ j → 0 < c i j) :
    pairSum w ^ 2 ≤ pairSum (fun i j => w i j * c i j) *
      pairSum (fun i j => w i j / c i j) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (univ : Finset (Fin 4 × Fin 4))
    (r := fun p => if p.1 ≠ p.2 then w p.1 p.2 else 0)
    (f := fun p => if p.1 ≠ p.2 then w p.1 p.2 * c p.1 p.2 else 0)
    (g := fun p => if p.1 ≠ p.2 then w p.1 p.2 / c p.1 p.2 else 0)
    (by intro p _; split_ifs with hp; exact mul_nonneg (hw _ _ hp) (hc _ _ hp).le; exact le_rfl)
    (by intro p _; split_ifs with hp; exact div_nonneg (hw _ _ hp) (hc _ _ hp).le; exact le_rfl)
    (by
      intro p _
      split_ifs with hp
      · have heq : (w p.1 p.2 * c p.1 p.2) * (w p.1 p.2 / c p.1 p.2) = w p.1 p.2 ^ 2 := by
          field_simp [ne_of_gt (hc _ _ hp)]
          ring
        rw [heq]
      · norm_num)
  simp only [Fintype.sum_prod_type] at h
  have hs (f : Fin 4 → Fin 4 → ℝ) :
      (∑ i, ∑ j, if i ≠ j then f i j else 0) = 2 * pairSum f := by unfold pairSum; ring
  rw [hs, hs, hs] at h
  nlinarith only [h]

lemma small_pair_sum_controls_roots (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Angular.Enclosing u) (h : Fin 4 → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hs : (∑ i, h i) = 1) (q : Fin 4 → Fin 4 → ℝ)
    (hc : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j))
    (hrec : ∀ i j, i ≠ j → h i + h j - 2 * Real.sqrt (h i) * Real.sqrt (h j) +
      Real.sqrt (h i) * Real.sqrt (h j) / Angular.cosine (u i) (u j) ≤ q i j)
    (hQ : pairSum q ≤ 203 / 100) :
    (∑ i, Real.sqrt (h i)) ^ 2 ≤ 84 / 25 := by
  let w : Fin 4 → Fin 4 → ℝ := fun i j => Real.sqrt (h i) * Real.sqrt (h j)
  let c : Fin 4 → Fin 4 → ℝ := fun i j => Angular.cosine (u i) (u j)
  let W : ℝ := pairSum w
  let R : ℝ := pairSum (fun i j => w i j / c i j)
  let E : ℝ := pairSum (fun i j => w i j * c i j)
  have hw : ∀ i j, 0 ≤ w i j := by intro i j; dsimp [w]; positivity
  have hR : 0 ≤ R := pairSum_nonneg (fun i j hij => div_nonneg (hw i j) (hc i j hij).le)
  have hE : E ≤ 1 := by
    have hspec := Angular.tetra_energy_le u hu he (fun i => Real.sqrt (h i))
      (fun i => Real.sqrt_nonneg _)
    have hsq (i : Fin 4) : Real.sqrt (h i) ^ 2 = h i := Real.sq_sqrt (hh i)
    simp_rw [hsq] at hspec
    rw [hs] at hspec
    exact hspec
  have hC : W ^ 2 ≤ E * R := pair_cauchy w c (fun i j _ => hw i j) hc
  have hWR : W ^ 2 ≤ R := hC.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hE hR)
  have hsum := pairSum_mono hrec
  have halg : pairSum (fun i j => h i + h j - 2 * Real.sqrt (h i) * Real.sqrt (h j) +
        Real.sqrt (h i) * Real.sqrt (h j) / Angular.cosine (u i) (u j)) =
      3 - 2 * W + R := by
    dsimp [W, R, w, c]
    rw [pairSum_fin_four _ (fun i j => by rw [Angular.cosine_symm]; ring),
      pairSum_fin_four _ (fun i j => by ring),
      pairSum_fin_four _ (fun i j => by rw [Angular.cosine_symm]; ring)]
    rw [Fin.sum_univ_four] at hs
    linarith
  rw [halg] at hsum
  have hW : W < 59 / 50 := by nlinarith only [hWR, hsum, hQ, sq_nonneg (W - 59 / 50)]
  have hroot : (∑ i, Real.sqrt (h i)) ^ 2 = 1 + 2 * W := by
    dsimp [W, w]
    rw [pairSum_fin_four _ (fun i j => by ring), Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at hs
    nlinarith [Real.sq_sqrt (hh 0), Real.sq_sqrt (hh 1), Real.sq_sqrt (hh 2), Real.sq_sqrt (hh 3)]
  rw [hroot]
  linarith

lemma core_cosine_gt (a b q c m : ℝ)
    (hab : 2 * (131 / 450) < a + b) (hm : m < 1 / 75)
    (hq : 0 ≤ q) (hpair : a + b ≤ 2 * c * q)
    (hupper : q ≤ (a + b) / 2 + 3 / 100 + 2 * m) : 5 / 6 < c := by
  by_contra hc
  have hc' : c ≤ 5 / 6 := le_of_not_gt hc
  have hmul := mul_le_mul_of_nonneg_right hc' hq
  nlinarith only [hab, hm, hpair, hupper, hmul]

/-- An acute three-vector core pushes the fourth vector to the opposite
side. The balancing weight bound `a₀ ≤ 1/2` gives the needed quantitative
estimate directly. -/
lemma obtuse_from_core (u : Config) (hu : ∀ i, ‖u i‖ = 1) (he : Angular.Enclosing u)
    (hcore : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → 7 / 18 < ⟪u i, u j⟫_ℝ) :
    ∀ j : Fin 4, j ≠ 0 → ⟪u 0, u j⟫_ℝ < -(7 / 18) := by
  obtain ⟨a, ha, hs, hb⟩ := he
  have ha0 := Angular.balance_weight_le_half u hu a ha hs hb 0
  let S : Finset (Fin 4) := univ.erase 0
  have hsum : (∑ i ∈ S, a i) = 1 - a 0 := by
    have h := Finset.sum_erase_add univ a (mem_univ (0 : Fin 4))
    rw [hs] at h
    dsimp [S]
    linarith
  have hsumpos : 0 < ∑ i ∈ S, a i := by rw [hsum]; linarith
  obtain ⟨k, hk, hak⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => ha i)).mp hsumpos
  intro j hj
  have hslack_nonneg : ∀ i ∈ S, 0 ≤ a i * (⟪u i, u j⟫_ℝ - 7 / 18) := by
    intro i hi
    exact mul_nonneg (ha i) (sub_nonneg.mpr (hcore i j (Finset.ne_of_mem_erase hi) hj).le)
  have hslack : 0 < ∑ i ∈ S, a i * (⟪u i, u j⟫_ℝ - 7 / 18) := by
    exact (Finset.sum_pos_iff_of_nonneg hslack_nonneg).mpr
      ⟨k, hk, mul_pos hak (sub_pos.mpr (hcore k j (Finset.ne_of_mem_erase hk) hj))⟩
  have hinner : (∑ i, a i * ⟪u i, u j⟫_ℝ) = 0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, hb, inner_zero_left]
  have herase : (∑ i ∈ S, a i * ⟪u i, u j⟫_ℝ) = -a 0 * ⟪u 0, u j⟫_ℝ := by
    have hh := Finset.sum_erase_add univ (fun i => a i * ⟪u i, u j⟫_ℝ) (mem_univ (0 : Fin 4))
    rw [hinner] at hh
    dsimp [S]
    linarith
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, herase, hsum] at hslack
  by_contra hh
  have hh' : -(7 / 18 : ℝ) ≤ ⟪u 0, u j⟫_ℝ := le_of_not_gt hh
  have hp := mul_nonneg (ha 0) (show 0 ≤ ⟪u 0, u j⟫_ℝ + 7 / 18 by linarith)
  nlinarith only [hslack, ha0, hp]

theorem normalized_sorted_bound (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Angular.Enclosing u) (h : Fin 4 → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hs : (∑ i, h i) = 1) (hmono : Monotone h)
    (z : Fin 4 → Fin 4 → E3) (q : Fin 4 → Fin 4 → ℝ)
    (hq : ∀ i j, q i j = ‖z i j‖) (hqsym : ∀ i j, q i j = q j i)
    (hz : ∀ i j, i ≠ j → h i ≤ ⟪u i, z i j⟫_ℝ ∧ h j ≤ ⟪u j, z i j⟫_ℝ)
    (hc : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j)) :
    203 / 100 < pairSum q := by
  by_contra hQ
  have hQ' : pairSum q ≤ 203 / 100 := le_of_not_gt hQ
  have hendpoint (i j : Fin 4) (hij : i ≠ j) :
      h i ≤ q i j ∧ h j ≤ q i j ∧ h i + h j ≤ 2 * Angular.cosine (u i) (u j) * q i j := by
    rw [hq]
    exact Halfspace.thresholds_le_norm _ _ _ (hu i) (hu j) _ _ (hz i j hij).1 (hz i j hij).2
  have hrec (i j : Fin 4) (hij : i ≠ j) :
      h i + h j - 2 * Real.sqrt (h i) * Real.sqrt (h j) +
        Real.sqrt (h i) * Real.sqrt (h j) / Angular.cosine (u i) (u j) ≤ q i j := by
    rw [hq]
    exact Halfspace.norm_ge_reciprocal_bound _ _ _ (hu i) (hu j) _ _ (hh i) (hh j)
      (hz i j hij).1 (hz i j hij).2 (hc i j hij)
  have hroots := small_pair_sum_controls_roots u hu he h hh hs q hc hrec hQ'
  have h01 := hendpoint 0 1 (by decide)
  have h02 := hendpoint 0 2 (by decide)
  have h03 := hendpoint 0 3 (by decide)
  have h12 := hendpoint 1 2 (by decide)
  have h13 := hendpoint 1 3 (by decide)
  have h23 := hendpoint 2 3 (by decide)
  have hm01 : h 0 ≤ h 1 := hmono (by decide)
  have hm12 : h 1 ≤ h 2 := hmono (by decide)
  have hm23 : h 2 ≤ h 3 := hmono (by decide)
  have hsum : h 0 + h 1 + h 2 + h 3 = 1 := by simpa only [Fin.sum_univ_four] using hs
  have hqsum : q 0 1 + q 0 2 + q 0 3 + q 1 2 + q 1 3 + q 2 3 ≤ 203 / 100 := by
    rwa [pairSum_fin_four q hqsym] at hQ'
  have hspread : h 3 - h 1 ≤ 3 / 100 + 2 * h 0 := by linarith [h01.2.1, h02.2.1, h03.2.1, h12.2.1, h13.2.1, h23.2.1]
  have hmin : h 0 < 1 / 75 := minimum_height_lt (h 0) (h 1) (h 2) (h 3)
    (hh 0) hm01 hm12 hm23 hsum hspread (by simpa only [Fin.sum_univ_four] using hroots)
  have hb : 131 / 450 < h 1 := by linarith
  have hqnonneg (i j : Fin 4) : 0 ≤ q i j := by rw [hq]; exact norm_nonneg _
  have hc12 : 5 / 6 < Angular.cosine (u 1) (u 2) := core_cosine_gt _ _ _ _ _
    (by linarith) hmin (hqnonneg 1 2) h12.2.2 (by
      linarith [h01.2.1, h02.2.1, h03.2.1, h13.1, h13.2.1, h23.1, h23.2.1])
  have hc13 : 5 / 6 < Angular.cosine (u 1) (u 3) := core_cosine_gt _ _ _ _ _
    (by linarith) hmin (hqnonneg 1 3) h13.2.2 (by
      linarith [h01.2.1, h02.2.1, h03.2.1, h12.1, h12.2.1, h23.1, h23.2.1])
  have hc23 : 5 / 6 < Angular.cosine (u 2) (u 3) := core_cosine_gt _ _ _ _ _
    (by linarith) hmin (hqnonneg 2 3) h23.2.2 (by
      linarith [h01.2.1, h02.2.1, h03.2.1, h12.1, h12.2.1, h13.1, h13.2.1])
  have hs12 : 7 / 18 < ⟪u 1, u 2⟫_ℝ := by
    nlinarith [Angular.cosine_sq _ _ (hu 1) (hu 2), sq_nonneg (Angular.cosine (u 1) (u 2) - 5 / 6)]
  have hs13 : 7 / 18 < ⟪u 1, u 3⟫_ℝ := by
    nlinarith [Angular.cosine_sq _ _ (hu 1) (hu 3), sq_nonneg (Angular.cosine (u 1) (u 3) - 5 / 6)]
  have hs23 : 7 / 18 < ⟪u 2, u 3⟫_ℝ := by
    nlinarith [Angular.cosine_sq _ _ (hu 2) (hu 3), sq_nonneg (Angular.cosine (u 2) (u 3) - 5 / 6)]
  have hcore (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) : 7 / 18 < ⟪u i, u j⟫_ℝ := by
    fin_cases i <;> fin_cases j <;>
      simp_all [real_inner_self_eq_norm_sq, hu, real_inner_comm]
  have hobt := obtuse_from_core u hu he hcore
  have hobtuse (j : Fin 4) (hj : j ≠ 0) (hp : 0 < h j) : (697 / 648 : ℝ) * h j < q 0 j := by
    rw [hq]
    exact Halfspace.norm_gt_obtuse_bound _ _ _ (hu 0) (hu j) _ hp
      ((hh 0).trans (hz 0 j (Ne.symm hj)).1) (hz 0 j (Ne.symm hj)).2 (hobt j hj)
  have ho1 := hobtuse 1 (by decide) (by linarith)
  have ho2 := hobtuse 2 (by decide) (by linarith)
  have ho3 := hobtuse 3 (by decide) (by linarith)
  linarith [h12.2.1, h13.2.1, h23.2.1]

lemma pairSum_reindex (f : Fin 4 → Fin 4 → ℝ) (e : Equiv.Perm (Fin 4)) :
    pairSum (fun i j => f (e i) (e j)) = pairSum f := by
  unfold pairSum
  congr 1
  calc
    _ = ∑ i, ∑ j, if e i ≠ e j then f (e i) (e j) else 0 := by
      simp only [e.injective.eq_iff]
    _ = ∑ i, ∑ j, if e i ≠ j then f (e i) j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => if e i ≠ j then f (e i) j else 0)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, if i ≠ j then f i j else 0)

lemma pairSum_div (f : Fin 4 → Fin 4 → ℝ) (H : ℝ) :
    pairSum (fun i j => f i j / H) = pairSum f / H := by
  have hp (i j : Fin 4) : (if i ≠ j then f i j / H else 0) =
      (if i ≠ j then f i j else 0) / H := by split_ifs <;> simp
  simp only [pairSum, hp, ← Finset.sum_div]
  ring

lemma enclosing_reindex (u : Config) (he : Angular.Enclosing u) (e : Equiv.Perm (Fin 4)) :
    Angular.Enclosing (u ∘ e) := by
  obtain ⟨a, ha, hs, hb⟩ := he
  refine ⟨a ∘ e, fun i => ha (e i), ?_, ?_⟩
  · exact (Equiv.sum_comp e a).trans hs
  · exact (Equiv.sum_comp e (fun i => a i • u i)).trans hb

/-- A point chosen only by the actual compact closed-edge minimization. -/
def ridgePoint (V : Config) (i j : Fin 4) : E3 :=
  Classical.choose ((FiniteGeometry.indexedFace_compact V _).exists_infDist_eq_dist
    (Facets.ridge_nonempty V i j) 0)

lemma ridgePoint_mem (V : Config) (i j : Fin 4) : ridgePoint V i j ∈ Facets.ridge V i j :=
  (Classical.choose_spec ((FiniteGeometry.indexedFace_compact V _).exists_infDist_eq_dist
    (Facets.ridge_nonempty V i j) 0)).1

lemma ridgePoint_norm (V : Config) (i j : Fin 4) : Facets.ridgeDistance V i j = ‖ridgePoint V i j‖ := by
  exact (Classical.choose_spec ((FiniteGeometry.indexedFace_compact V _).exists_infDist_eq_dist
    (Facets.ridge_nonempty V i j) 0)).2.trans (dist_zero_left _)

theorem edge_face_203_zero (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V) :
    (203 / 100 : ℝ) * closedFaceSum V 0 < edgeDistanceSum V 0 := by
  let H : ℝ := ∑ i, Facets.height V i
  have hH : 0 < H := Facets.sum_height_pos V hV hP
  let e : Equiv.Perm (Fin 4) := Tuple.sort (Facets.height V)
  let u : Config := Facets.normal V hV ∘ e
  let h : Fin 4 → ℝ := fun i => Facets.height V (e i) / H
  let z : Fin 4 → Fin 4 → E3 := fun i j => H⁻¹ • ridgePoint V (e i) (e j)
  let q : Fin 4 → Fin 4 → ℝ := fun i j => Facets.ridgeDistance V (e i) (e j) / H
  have hu : ∀ i, ‖u i‖ = 1 := fun i => Facets.normal_unit V hV (e i)
  have he : Angular.Enclosing u := enclosing_reindex _ (Facets.normal_enclosing V hV hP) e
  have hh : ∀ i, 0 ≤ h i := fun i => div_nonneg (Facets.height_nonneg V (e i)) hH.le
  have hs : (∑ i, h i) = 1 := by
    dsimp [h]
    rw [← Finset.sum_div, Equiv.sum_comp e (Facets.height V)]
    exact div_self (ne_of_gt hH)
  have hmono : Monotone h := by
    intro i j hij
    apply (div_le_div_iff_of_pos_right hH).mpr
    exact Tuple.monotone_sort (Facets.height V) hij
  have hq (i j : Fin 4) : q i j = ‖z i j‖ := by
    dsimp [q, z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hH),
      ← ridgePoint_norm, inv_mul_eq_div]
  have hqsym (i j : Fin 4) : q i j = q j i := by
    dsimp [q]
    rw [Facets.ridgeDistance_symm V (e i) (e j)]
  have hz (i j : Fin 4) (_ : i ≠ j) : h i ≤ ⟪u i, z i j⟫_ℝ ∧ h j ≤ ⟪u j, z i j⟫_ℝ := by
    obtain ⟨hi, hj⟩ := Facets.ridge_inner_lower V hV hP (e i) (e j) (ridgePoint_mem V (e i) (e j))
    dsimp [h, u, z]
    rw [inner_smul_right, inner_smul_right, inv_mul_eq_div, inv_mul_eq_div]
    exact ⟨div_le_div_of_nonneg_right hi hH.le, div_le_div_of_nonneg_right hj hH.le⟩
  have hc (i j : Fin 4) (hij : i ≠ j) : 0 < Angular.cosine (u i) (u j) :=
    Facets.cosine_pos V hV hP (e i) (e j) (e.injective.ne hij)
  have hbound := normalized_sorted_bound u hu he h hh hs hmono z q hq hqsym hz hc
  have hqsum : pairSum q = edgeDistanceSum V 0 / H := by
    dsimp [q]
    rw [pairSum_div, pairSum_reindex, Facets.ridge_sum_eq_edge_sum]
  rw [hqsum] at hbound
  have hmul := (lt_div_iff₀ hH).mp hbound
  have hH' : H = closedFaceSum V 0 := Facets.sum_height_eq V
  rwa [hH'] at hmul

end ShieldsKazarinoff.FacetRefinement

namespace ShieldsKazarinoff

/-- A uniform strict improvement of Shields' third inequality for actual
closed faces, including every boundary point of the tetrahedron. -/
theorem shields_edge_face_203 (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (203 / 100 : ℝ) * closedFaceSum V P < FiniteGeometry.edgeDistanceSum V P := by
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := FacetRefinement.edge_face_203_zero W hW h0
  rw [← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.edgeDistanceSum_translate] at h
  exact h

end ShieldsKazarinoff
