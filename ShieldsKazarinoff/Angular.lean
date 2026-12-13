import ShieldsKazarinoff.AngularVariation
import ShieldsKazarinoff.AngularBoundary
import ShieldsKazarinoff.TransferCoplanar

/-! # The four-direction spectral inequality

The proof maximizes the actual angular energy on the compact set of enclosing
unit configurations. An interior maximum is excluded by the positive trace
of the explicit second variation. Affine dependence or a zero barycentric
coefficient supplies an enclosing triple, where the elementary block estimate
applies. Positive weights are treated first and zero weights by continuity.

This is an uncompiled source draft, with no spectral certificate premise.
-/

noncomputable section
open Set Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma energy_reindex {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ)
    (e : Equiv.Perm (Fin N)) : energy (u ∘ e) (x ∘ e) = energy u x := by
  classical
  unfold energy
  congr 1
  calc
    _ = ∑ i, ∑ j, if e i ≠ e j then
        x (e i) * x (e j) * cosine (u (e i)) (u (e j)) else 0 := by
      simp only [Function.comp_apply, e.injective.eq_iff]
    _ = ∑ i, ∑ j, if e i ≠ j then
        x (e i) * x j * cosine (u (e i)) (u j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => if e i ≠ j then
        x (e i) * x j * cosine (u (e i)) (u j) else 0)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, if i ≠ j then
      x i * x j * cosine (u i) (u j) else 0)

lemma sum_squares_reindex {N : ℕ} (x : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    (∑ i, (x (e i)) ^ 2) = ∑ i, x i ^ 2 := Equiv.sum_comp e (fun i => x i ^ 2)

lemma enclosing_first_three_of_face (u : Config) (hface : (0 : E3) ∈ closedFace u 3) :
    Enclosing (fun i : Fin 3 => u i.castSucc) := by
  obtain ⟨a, ha, hs, hz, hb⟩ := closedFace_barycentric hface
  refine ⟨fun i => a i.castSucc, (fun i => ha i.castSucc), ?_, ?_⟩
  · simpa only [Fin.sum_univ_four, Fin.sum_univ_three, hz, add_zero] using hs
  · simpa only [Fin.sum_univ_four, Fin.sum_univ_three, hz, zero_smul, add_zero] using hb

lemma tetra_energy_le_of_enclosing_face (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (i : Fin 4) (hface : (0 : E3) ∈ closedFace u i)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) : energy u x ≤ ∑ i, x i ^ 2 := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 3 i
  have he : e 3 = i := by simp [e]
  have hf : (0 : E3) ∈ closedFace (u ∘ e) 3 := by
    change (0 : E3) ∈ closedFace (reindex u e) 3
    rw [closedFace_reindex, he]
    exact hface
  have hb := tetra_energy_le_of_enclosing_first_three (u ∘ e)
    (fun j => hu (e j)) (enclosing_first_three_of_face (u ∘ e) hf)
    (x ∘ e) (fun j => hx (e j))
  simpa only [energy_reindex, Function.comp_apply, sum_squares_reindex] using hb

lemma tetra_energy_lt_of_enclosing_face (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (hd : Pairwise (fun i j => u i ≠ u j))
    (i : Fin 4) (hface : (0 : E3) ∈ closedFace u i)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) : energy u x < ∑ i, x i ^ 2 := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 3 i
  have he : e 3 = i := by simp [e]
  have hf : (0 : E3) ∈ closedFace (u ∘ e) 3 := by
    change (0 : E3) ∈ closedFace (reindex u e) 3
    rw [closedFace_reindex, he]
    exact hface
  have henc := enclosing_first_three_of_face (u ∘ e) hf
  have hcol : (∑ j : Fin 3, cosine (u (e j.castSucc)) (u (e 3)) ^ 2) < 2 := by
    have hc := cosine_column_sq_lt (by norm_num : 3 ≤ 3)
      (fun j : Fin 3 => u (e j.castSucc)) (fun j => hu (e j.castSucc))
      henc (u (e 3)) (hu (e 3)) (fun j => hd (fun hj => by
        have hh := e.injective hj
        have hv := congrArg Fin.val hh
        simp only [Fin.val_castSucc] at hv
        omega))
    norm_num at hc ⊢
    exact hc
  have hb := tetra_energy_lt_of_enclosing_first_three (u ∘ e)
    (fun j => hu (e j)) henc hcol (x ∘ e) (fun j => hx (e j))
  simpa only [energy_reindex, Function.comp_apply, sum_squares_reindex] using hb

/-- An interior affinely independent unit configuration has no antipodal
pair. Otherwise zero lies on an edge and hence on a proper face. -/
lemma interior_cosine_pos (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (hnd : Nondegenerate u) (hI : InteriorAtZero u) :
    ∀ i j, i ≠ j → 0 < cosine (u i) (u j) := by
  intro i j _
  by_contra hc
  have hz : cosine (u i) (u j) = 0 :=
    le_antisymm (le_of_not_gt hc) (cosine_nonneg _ _)
  have hsum : u i + u j = 0 := by
    have hn := cosine_eq_half_norm (u i) (u j) (hu i) (hu j)
    have hn0 : ‖u i + u j‖ = 0 := by linarith
    exact norm_eq_zero.mp hn0
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 4)
  have hm : midpoint ℝ (u i) (u j) = 0 := by
    rw [midpoint_eq_smul_add, hsum, smul_zero]
  have hmem := (convex_convexHull ℝ (faceVertices u k)).midpoint_mem
    (vertex_mem_closedFace u hki.symm) (vertex_mem_closedFace u hkj.symm)
  rw [hm] at hmem
  exact interior_not_closedFace u hnd hI k hmem

theorem tetra_no_interior_energy_maximum (u : Config)
    (hu : ∀ i, ‖u i‖ = 1) (hnd : Nondegenerate u) (hI : InteriorAtZero u)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (hmax : IsMaxOn (fun w : Config => energy w x) tetraUnitEnclosingSet u) : False := by
  obtain ⟨a, ha, hs, hb⟩ := hI
  have hc := interior_cosine_pos u hu hnd ⟨a, ha, hs, hb⟩
  have hd : Pairwise (fun i j => u i ≠ u j) := fun _ _ hij hh => hij (hnd.injective hh)
  have hsecond (v : E3) : shiftEnergySecond u x v ≤ 0 := by
    have hf := tetra_normalizedShift_eventually_feasible u hnd hu a ha hs hb v
    have hm : IsLocalMax (fun t => energy (normalizedShift u v t) x) 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), energy (normalizedShift u v t) x ≤
        energy (normalizedShift u v 0) x
      filter_upwards [hf] with t ht
      rw [normalizedShift_zero u hu v]
      exact (isMaxOn_iff.mp hmax) (normalizedShift u v t) ht
    exact (jet_shift_energy u x hu hc v).second_nonpos_of_localMax hm
  have hle : (∑ l : Fin 3,
      shiftEnergySecond u x (EuclideanSpace.basisFun (Fin 3) ℝ l)) ≤ 0 :=
    Finset.sum_nonpos (fun l _ => hsecond _)
  exact (not_lt_of_ge hle) (tetra_shiftEnergySecond_trace_pos u x hu hx hd hc)

lemma tetra_maximum_has_enclosing_face (u : Config)
    (hu : u ∈ tetraUnitEnclosingSet) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (hmax : IsMaxOn (fun w : Config => energy w x) tetraUnitEnclosingSet u) :
    ∃ i : Fin 4, (0 : E3) ∈ closedFace u i := by
  by_cases hnd : Nondegenerate u
  · obtain ⟨a, ha, hs, hb⟩ := hu.2
    by_cases hpos : ∀ i, 0 < a i
    · exact (tetra_no_interior_energy_maximum u hu.1 hnd ⟨a, hpos, hs, hb⟩ x hx hmax).elim
    · push_neg at hpos
      obtain ⟨i, hi⟩ := hpos
      have hai : a i = 0 := le_antisymm hi (ha i)
      have hf := mem_closedFace_of_barycentric u i a ha hs hai
      rw [hb] at hf
      exact ⟨i, hf⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := degenerate_two_enclosing_faces u hnd
      ((tetra_enclosing_iff u).mp hu.2)
    exact ⟨i, hi⟩

theorem tetra_energy_le_pos (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    energy u x ≤ ∑ i, x i ^ 2 := by
  obtain ⟨w, hw, hm⟩ := isCompact_tetraUnitEnclosingSet.exists_isMaxOn
    ⟨u, hu, he⟩ (energy_continuous x).continuousOn
  obtain ⟨i, hi⟩ := tetra_maximum_has_enclosing_face w hw x hx hm
  exact ((isMaxOn_iff.mp hm) u ⟨hu, he⟩).trans
    (tetra_energy_le_of_enclosing_face w hw.1 i hi x (fun i => (hx i).le))

/-- The tetrahedral half-angle spectral inequality, including zero
coefficients and collapsed enclosing configurations. -/
theorem tetra_energy_le (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    energy u x ≤ ∑ i, x i ^ 2 := by
  let f : ℝ → ℝ := fun t => energy u (fun i => x i + t) - ∑ i, (x i + t) ^ 2
  have hf : Continuous f := by
    dsimp [f]
    exact ((energy_weights_continuous u).comp (by fun_prop)).sub (by fun_prop)
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (energy u x - ∑ i, x i ^ 2)) := by
    simpa [f] using hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : ∀ i, 0 < x i + t := fun i => add_pos_of_nonneg_of_pos (hx i) ht
    exact sub_nonpos.mpr (tetra_energy_le_pos u hu he (fun i => x i + t) hp)
  exact sub_nonpos.mp (le_of_tendsto ht hle)

/-- Strictness for positive weights and pairwise different directions. -/
theorem tetra_energy_lt_pos (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (hd : Pairwise (fun i j => u i ≠ u j)) :
    energy u x < ∑ i, x i ^ 2 := by
  have hle := tetra_energy_le_pos u hu he x hx
  by_contra hlt
  have heq : energy u x = ∑ i, x i ^ 2 := le_antisymm hle (le_of_not_gt hlt)
  have hm : IsMaxOn (fun w : Config => energy w x) tetraUnitEnclosingSet u := by
    rw [isMaxOn_iff]
    intro w hw
    rw [heq]
    exact tetra_energy_le_pos w hw.1 hw.2 x hx
  obtain ⟨i, hi⟩ := tetra_maximum_has_enclosing_face u ⟨hu, he⟩ x hx hm
  have hs := tetra_energy_lt_of_enclosing_face u hu hd i hi x hx
  exact (ne_of_lt hs) heq

/-- The quadratic-form statement extends to all real coefficients by
replacing them with their absolute values. -/
theorem tetra_energy_le_real (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) : energy u x ≤ ∑ i, x i ^ 2 := by
  have h := tetra_energy_le u hu he (fun i => |x i|) (fun i => abs_nonneg _)
  simpa only [sq_abs] using (energy_abs_le u x).trans h

end ShieldsKazarinoff.Angular
