import ShieldsKazarinoff.PlanesDual

/-!
# Oriented equations of the four supporting planes

Affine-basis coordinates give an intrinsic construction in the actual E3
model. Their linear parts are represented by vectors using Riesz; the
negative normalized gradients are the outward face normals.
Uncompiled draft with explicit proof scripts.
-/

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

def tetraBasis (V : Config) (hV : Nondegenerate V) : AffineBasis (Fin 4) ℝ E3 where
  toFun := V
  ind' := hV
  tot' := (show AffineIndependent ℝ V from hV).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [E3])

@[simp] lemma tetraBasis_apply (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    tetraBasis V hV i = V i := rfl

def tetraCoord (V : Config) (hV : Nondegenerate V) (i : Fin 4) : E3 →ᵃ[ℝ] ℝ :=
  (tetraBasis V hV).coord i

@[simp] lemma tetraCoord_vertex_same (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    tetraCoord V hV i (V i) = 1 :=
  (tetraBasis V hV).coord_apply_eq i

lemma tetraCoord_vertex_other (V : Config) (hV : Nondegenerate V)
    (i j : Fin 4) (hji : j ≠ i) : tetraCoord V hV i (V j) = 0 :=
  (tetraBasis V hV).coord_apply_ne (Ne.symm hji)

lemma supportingPlane_iff_coord_zero (V : Config) (hV : Nondegenerate V)
    (i : Fin 4) (X : E3) :
    X ∈ (supportingPlane V i : Set E3) ↔ tetraCoord V hV i X = 0 := by
  constructor
  · intro hX
    refine affineSpan_induction hX ?_ ?_
    · rintro Y ⟨j, hji, rfl⟩
      exact tetraCoord_vertex_other V hV i j hji
    · intro c u v w hu hv hw
      rw [AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub,
        hu, hv, hw]
      simp
  · intro hX
    let w : Fin 4 → ℝ := fun j => tetraCoord V hV j X
    have hs : (∑ j, w j) = 1 := (tetraBasis V hV).sum_coord_apply_eq_one X
    have hz : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
        j ∉ ({j : Fin 4 | j ≠ i} : Set (Fin 4)) → w j = 0 := by
      intro j _ hj
      have hji : j = i := by simpa using hj
      subst j
      exact hX
    have hm := affineCombination_mem_affineSpan_image hs hz V
    have heq : (Finset.univ.affineCombination ℝ V w) = X := by
      exact (tetraBasis V hV).affineCombination_coord_eq_self X
    rw [heq] at hm
    exact hm

def coordGradient (V : Config) (hV : Nondegenerate V) (i : Fin 4) : E3 :=
  (InnerProductSpace.toDual ℝ E3).symm
    (tetraCoord V hV i).linear.toContinuousLinearMap

lemma inner_coordGradient (V : Config) (hV : Nondegenerate V) (i : Fin 4) (X : E3) :
    ⟪coordGradient V hV i, X⟫_ℝ = (tetraCoord V hV i).linear X := by
  exact InnerProductSpace.toDual_symm_apply

lemma tetraCoord_decomposition (V : Config) (hV : Nondegenerate V)
    (i : Fin 4) (X : E3) :
    tetraCoord V hV i X = ⟪coordGradient V hV i, X⟫_ℝ + tetraCoord V hV i 0 := by
  rw [inner_coordGradient]
  exact congrFun (tetraCoord V hV i).decomp X

lemma coordGradient_ne_zero (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    coordGradient V hV i ≠ 0 := by
  obtain ⟨j, hji⟩ := exists_ne i
  intro hzero
  have hi := tetraCoord_decomposition V hV i (V i)
  have hj := tetraCoord_decomposition V hV i (V j)
  rw [tetraCoord_vertex_same, hzero, inner_zero_left, zero_add] at hi
  rw [tetraCoord_vertex_other V hV i j hji, hzero, inner_zero_left, zero_add] at hj
  linarith

def coordNormal (V : Config) (hV : Nondegenerate V) (i : Fin 4) : E3 :=
  -(‖coordGradient V hV i‖⁻¹) • coordGradient V hV i

def coordLevel (V : Config) (hV : Nondegenerate V) (i : Fin 4) : ℝ :=
  tetraCoord V hV i 0 / ‖coordGradient V hV i‖

lemma coordNormal_norm (V : Config) (hV : Nondegenerate V) (i : Fin 4) :
    ‖coordNormal V hV i‖ = 1 := by
  have hn : 0 < ‖coordGradient V hV i‖ := norm_pos_iff.mpr (coordGradient_ne_zero V hV i)
  rw [coordNormal, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ (ne_of_gt hn)]

lemma coord_slack (V : Config) (hV : Nondegenerate V) (i : Fin 4) (X : E3) :
    coordLevel V hV i - ⟪coordNormal V hV i, X⟫_ℝ =
      tetraCoord V hV i X / ‖coordGradient V hV i‖ := by
  rw [coordLevel, coordNormal, real_inner_smul_left,
    tetraCoord_decomposition V hV i X]
  ring

def geometricPlaneModel (V : Config) (hV : Nondegenerate V) : PlaneModel V where
  normal := coordNormal V hV
  level := coordLevel V hV
  unit := coordNormal_norm V hV
  opposite_strict := by
    intro i
    have hn : 0 < ‖coordGradient V hV i‖ := norm_pos_iff.mpr (coordGradient_ne_zero V hV i)
    have h := coord_slack V hV i (V i)
    rw [tetraCoord_vertex_same] at h
    have hdiv : 0 < 1 / ‖coordGradient V hV i‖ := one_div_pos.mpr hn
    linarith
  facet_eq := by
    intro i j hji
    have h := coord_slack V hV i (V j)
    rw [tetraCoord_vertex_other V hV i j hji, zero_div] at h
    linarith
  plane_eq := by
    intro i
    ext X
    rw [supportingPlane_iff_coord_zero]
    change tetraCoord V hV i X = 0 ↔
      ⟪coordNormal V hV i, X⟫_ℝ = coordLevel V hV i
    have hn : ‖coordGradient V hV i‖ ≠ 0 := norm_ne_zero_iff.mpr (coordGradient_ne_zero V hV i)
    have h := coord_slack V hV i X
    constructor
    · intro hzero
      rw [hzero, zero_div] at h
      linarith
    · intro hplane
      have hdiv : tetraCoord V hV i X / ‖coordGradient V hV i‖ = 0 := by
        linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hn

theorem exists_planeModel (V : Config) (hV : Nondegenerate V) : Nonempty (PlaneModel V) :=
  ⟨geometricPlaneModel V hV⟩

end ShieldsKazarinoff
