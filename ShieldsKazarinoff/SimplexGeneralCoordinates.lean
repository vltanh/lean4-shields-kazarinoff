import ShieldsKazarinoff.FiniteGeometry

/-!
# Affine coordinates for full-dimensional simplices

The vertices and their affine independence are the input. Cardinality equal
to dimension plus one supplies an actual affine basis. Its coordinate
gradients and outward normals are constructed by the real Riesz isometry.
This is an uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.SimplexGeneral
open FiniteGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def basis (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) : AffineBasis (Fin N) ℝ E where
  toFun := V
  ind' := hV
  tot' := hV.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hd)

@[simp] lemma basis_apply (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) : basis V hV hd i = V i := rfl

def coord (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) : E →ᵃ[ℝ] ℝ :=
  (basis V hV hd).coord i

@[simp] lemma coord_vertex_same (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) : coord V hV hd i (V i) = 1 :=
  (basis V hV hd).coord_apply_eq i

lemma coord_vertex_other (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i j : Fin N) (hji : j ≠ i) :
    coord V hV hd i (V j) = 0 := (basis V hV hd).coord_apply_ne (Ne.symm hji)

lemma coord_barycentric (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (w : Fin N → ℝ)
    (hs : (∑ j, w j) = 1) (i : Fin N) :
    coord V hV hd i (∑ j, w j • V j) = w i := by
  have h := (basis V hV hd).coord_apply_combination_of_mem
    (s := Finset.univ) (i := i) (Finset.mem_univ i) hs
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at h
  exact h

lemma coord_nonneg (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hP : Encloses V 0) (i : Fin N) :
    0 ≤ coord V hV hd i 0 := by
  obtain ⟨w, hw, hs, hv⟩ := (encloses_iff_weights V 0).mp hP
  rw [← hv, coord_barycentric V hV hd w hs]
  exact hw i

lemma coord_nonneg_at (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (P : E) (hP : Encloses V P) (i : Fin N) :
    0 ≤ coord V hV hd i P := by
  obtain ⟨w, hw, hs, hv⟩ := (encloses_iff_weights V P).mp hP
  rw [← hv, coord_barycentric V hV hd w hs]
  exact hw i

lemma facet_barycentric (V : Fin N → E) (i : Fin N) {X : E}
    (hX : X ∈ closedFacet V i) :
    ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      w i = 0 ∧ (∑ j, w j • V j) = X := by
  obtain ⟨w, hw, hs, hz, hv⟩ := indexedFace_barycentric V (univ.erase i) hX
  exact ⟨w, hw, hs, hz i (by simp), hv⟩

lemma mem_facet_of_barycentric (V : Fin N → E) (i : Fin N) (w : Fin N → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1) (hi : w i = 0) :
    (∑ j, w j • V j) ∈ closedFacet V i := by
  apply mem_indexedFace_of_barycentric V (univ.erase i) w hw hs
  intro j hj
  have hji : j = i := by simpa using hj
  simpa only [hji] using hi

lemma coord_zero_on_facet (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) {X : E}
    (hX : X ∈ closedFacet V i) : coord V hV hd i X = 0 := by
  obtain ⟨w, hw, hs, hi, hv⟩ := facet_barycentric V i hX
  rw [← hv, coord_barycentric V hV hd w hs, hi]

def coordGradient (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) : E :=
  (InnerProductSpace.toDual ℝ E).symm (coord V hV hd i).linear.toContinuousLinearMap

lemma inner_coordGradient (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) (X : E) :
    ⟪coordGradient V hV hd i, X⟫_ℝ = (coord V hV hd i).linear X :=
  InnerProductSpace.toDual_symm_apply

lemma coord_decomposition (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) (X : E) :
    coord V hV hd i X = ⟪coordGradient V hV hd i, X⟫_ℝ + coord V hV hd i 0 := by
  rw [inner_coordGradient]
  exact congrFun (coord V hV hd i).decomp X

lemma coordGradient_ne_zero (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (i : Fin N) :
    coordGradient V hV hd i ≠ 0 := by
  obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
  intro hz
  have hi := coord_decomposition V hV hd i (V i)
  have hj := coord_decomposition V hV hd i (V j)
  rw [coord_vertex_same, hz, inner_zero_left, zero_add] at hi
  rw [coord_vertex_other V hV hd i j hji, hz, inner_zero_left, zero_add] at hj
  linarith

def coordNormal (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) : E :=
  -(‖coordGradient V hV hd i‖⁻¹) • coordGradient V hV hd i

def coordLevel (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) : ℝ :=
  coord V hV hd i 0 / ‖coordGradient V hV hd i‖

lemma coordNormal_norm (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (hN : 3 ≤ N) (i : Fin N) :
    ‖coordNormal V hV hd i‖ = 1 := by
  have hn := norm_pos_iff.mpr (coordGradient_ne_zero V hV hd hN i)
  rw [coordNormal, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ (ne_of_gt hn)]

lemma coord_slack (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (i : Fin N) (X : E) :
    coordLevel V hV hd i - ⟪coordNormal V hV hd i, X⟫_ℝ =
      coord V hV hd i X / ‖coordGradient V hV hd i‖ := by
  rw [coordLevel, coordNormal, real_inner_smul_left, coord_decomposition V hV hd i X]
  ring

lemma coordinate_linear_sum (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (v : E) :
    (∑ i, (coord V hV hd i).linear v) = 0 := by
  have h (i : Fin N) : coord V hV hd i v =
      (coord V hV hd i).linear v + coord V hV hd i 0 :=
    congrFun (coord V hV hd i).decomp v
  have hv := (basis V hV hd).sum_coord_apply_eq_one v
  have hz := (basis V hV hd).sum_coord_apply_eq_one (0 : E)
  change (∑ i, coord V hV hd i v) = 1 at hv
  change (∑ i, coord V hV hd i 0) = 1 at hz
  simp_rw [h] at hv
  rw [Finset.sum_add_distrib, hz] at hv
  linarith

lemma coordinate_linear_reconstruct (V : Fin N → E) (hV : AffineIndependent ℝ V)
    (hd : N = Module.finrank ℝ E + 1) (v : E) :
    (∑ i, (coord V hV hd i).linear v • V i) = v := by
  have h (i : Fin N) : (coord V hV hd i).linear v =
      coord V hV hd i v - coord V hV hd i 0 := by
    have ht := congrFun (coord V hV hd i).decomp v
    linarith
  simp_rw [h, sub_smul]
  rw [Finset.sum_sub_distrib]
  have hv := (basis V hV hd).linear_combination_coord_eq_self v
  have hz := (basis V hV hd).linear_combination_coord_eq_self (0 : E)
  change (∑ i, coord V hV hd i v • V i) = v at hv
  change (∑ i, coord V hV hd i 0 • V i) = 0 at hz
  rw [hv, hz, sub_zero]

lemma affineIndependent_iff_weights (V : Fin N → E) : AffineIndependent ℝ V ↔
    ∀ w : Fin N → ℝ, (∑ i, w i) = 0 → (∑ i, w i • V i) = 0 → ∀ i, w i = 0 := by
  rw [affineIndependent_iff_of_fintype]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  rw [Finset.weightedVSub_eq_linear_combination _ hw]

lemma affineIndependent_translate (V : Fin N → E) (hV : AffineIndependent ℝ V) (P : E) :
    AffineIndependent ℝ (translate V P) := by
  apply (affineIndependent_iff_weights _).mpr
  intro w hs hv
  have hv' : (∑ i, w i • V i) = 0 := by
    simpa only [translate, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hs, zero_smul, sub_zero] using hv
  exact (affineIndependent_iff_weights V).mp hV w hs hv'

end ShieldsKazarinoff.SimplexGeneral
