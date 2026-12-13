module

public import ShieldsKazarinoff.AngularGeneral
public import ShieldsKazarinoff.AngularBoundary

/-!
# The tetrahedral angular inequality

The enclosing angular inequalities specialize to tetrahedral configurations.
An enclosing face provides the boundary estimate used by the strict inequality.
-/

@[expose] public section

noncomputable section
open Set Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

theorem tetra_normalizedShift_eventually_feasible (u : Config)
    (hu : Nondegenerate u) (hunit : ∀ i, ‖u i‖ = 1)
    (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (has : (∑ i, a i) = 1)
    (hbal : (∑ i, a i • u i) = 0) (v : E3) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ i, ‖normalizedShift u v t i‖ = 1) ∧ Enclosing (normalizedShift u v t) := by
  have htop : affineSpan ℝ (Set.range u) = ⊤ :=
    hu.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E3])
  have hspan : v ∈ Submodule.span ℝ (Set.range u) :=
    vectorSpan_le_linearSpan u (by
      rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E3 E3 htop]
      trivial)
  obtain ⟨α, hαs, hαv⟩ := span_variation_coordinates u a has hbal ⟨v, hspan⟩
  exact normalizedShift_eventually_feasible u hunit v a α ha has hbal hαs hαv

def tetraUnitEnclosingSet : Set Config :=
  {u | (∀ i, ‖u i‖ = 1) ∧ Enclosing u}

lemma tetra_enclosing_iff (u : Config) : Enclosing u ↔ (0 : E3) ∈ carrier u := by
  constructor
  · rintro ⟨a, ha, hs, hb⟩
    have h := mem_carrier_of_barycentric u a ha hs
    rwa [hb] at h
  · intro h
    obtain ⟨a, ha, hs, hb⟩ := carrier_barycentric h
    exact ⟨a, ha, hs, hb⟩

theorem isCompact_tetraUnitEnclosingSet : IsCompact tetraUnitEnclosingSet :=
  isCompact_unitEnclosingSet

lemma enclosing_first_three_of_face (u : Config) (hface : (0 : E3) ∈ closedFace u 3) :
    Enclosing (fun i : Fin 3 => u i.castSucc) := by
  obtain ⟨a, ha, hs, hz, hb⟩ := closedFace_barycentric hface
  have hlast : Fin.last 3 = 3 := rfl
  refine ⟨fun i => a i.castSucc, (fun i => ha i.castSucc), ?_, ?_⟩
  · simpa only [Fin.sum_univ_castSucc, hlast, hz, add_zero] using hs
  · simpa only [Fin.sum_univ_castSucc, hlast, hz, zero_smul, add_zero] using hb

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
      henc (u (e 3)) (hu (e 3)) (fun j => hd
        (e.injective.ne (show j.castSucc ≠ (3 : Fin 4) from Fin.castSucc_ne_last j)))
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
  obtain ⟨a, ha, hs, hb⟩ := hI
  exact general_interior_cosine_pos (by decide : 4 ≤ 4) u hu hnd a ha hs hb

theorem tetra_no_interior_energy_maximum (u : Config)
    (hu : ∀ i, ‖u i‖ = 1) (hnd : Nondegenerate u) (hI : InteriorAtZero u)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (hmax : IsMaxOn (fun w : Config => energy w x) tetraUnitEnclosingSet u) : False := by
  obtain ⟨a, ha, hs, hb⟩ := hI
  exact general_no_interior_energy_maximum (by decide : 4 ≤ 4) u hu hnd a ha hs hb x hx hmax

lemma tetra_maximum_has_enclosing_face (u : Config)
    (hu : u ∈ tetraUnitEnclosingSet) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (hmax : IsMaxOn (fun w : Config => energy w x) tetraUnitEnclosingSet u) :
    ∃ i : Fin 4, (0 : E3) ∈ closedFace u i := by
  obtain ⟨a, i, ha, hs, hb, hi⟩ :=
    general_maximum_has_enclosing_omission (by decide : 4 ≤ 4) u hu x hx hmax
  exact ⟨i, hb ▸ mem_closedFace_of_barycentric u i a ha hs hi⟩

theorem tetra_energy_le_pos (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    energy u x ≤ ∑ i, x i ^ 2 := by
  have h := general_energy_le_pos (by decide : 2 ≤ 4) u hu he x hx
  norm_num at h
  exact h

/-- The tetrahedral half-angle spectral inequality, including zero
coefficients and collapsed enclosing configurations. -/
theorem tetra_energy_le (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    energy u x ≤ ∑ i, x i ^ 2 := by
  have h := general_energy_le (by decide : 2 ≤ 4) u hu he x hx
  norm_num at h
  exact h

/-- Strictness for positive weights and pairwise different directions. -/
theorem tetra_energy_lt_pos (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (hd : Pairwise (fun i j => u i ≠ u j)) :
    energy u x < ∑ i, x i ^ 2 := by
  have h := general_energy_lt_pos (by decide : 4 ≤ 4) u hu he x hx hd
  norm_num at h
  exact h

/-- The quadratic-form statement extends to all real coefficients by
replacing them with their absolute values. -/
theorem tetra_energy_le_real (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 4 → ℝ) : energy u x ≤ ∑ i, x i ^ 2 := by
  have h := tetra_energy_le u hu he (fun i => |x i|) (fun i => abs_nonneg _)
  simpa only [sq_abs] using (energy_abs_le u x).trans h

end ShieldsKazarinoff.Angular
