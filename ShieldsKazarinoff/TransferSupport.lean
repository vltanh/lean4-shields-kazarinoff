import ShieldsKazarinoff.TransferGramSupport

/-!
# Stationary support classification

Source-only draft with no admitted goals.  Both interior and facet cases
use the same acyclic support graph and the same boundary-valid Gram
obstruction.  Only the stress positivity argument differs.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma full_support_of_pair_variation (V : Config) (hV : Nondegenerate V)
    (p : (i : Fin 4) → FaceProjection V i)
    (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0) (c : ℝ)
    (hc : 0 < c) (hr : ∀ j, V j ≠ 0)
    (hrows : TwoPositiveRows p) (hcols : TwoPositiveColumns p)
    (hweights : ∀ i j, ExtraZero p i j → 0 < w i + w j)
    (hpair : PairFirstVariation V p c)
    (hintersect : ∀ ⦃i j k l⦄, ExtraZero p i j → ExtraZero p k l →
      i = k ∨ i = l ∨ j = k ∨ j = l) :
    ∀ i j, j ≠ i → 0 < (p i).coeff j := by
  have hnone : ∀ i j, ¬ ExtraZero p i j := by
    apply no_arrows_of_complementary_rule (ExtraZero p) (fun j => ‖V j‖)
      (extraZero_outdegree p hrows) (extraZero_indegree p hcols)
      (extraZero_decreases_radius V hV p c hc hr hpair) hintersect
    intro i j hij hcomplement
    apply full_complementary_row_impossible V hV p w hw hws hwV c hc hr hrows
      i j hij.1 hij.2 (hweights i j hij) (hpair i j hij)
    intro k hki hkj l hlk
    apply lt_of_le_of_ne ((p k).nonneg l)
    intro hzero
    exact hcomplement k hki hkj l ⟨Ne.symm hlk, hzero.symm⟩
  intro i j hji
  apply lt_of_le_of_ne ((p i).nonneg j)
  intro hzero
  exact hnone i j ⟨Ne.symm hji, hzero.symm⟩

theorem interior_stationary_supports_full (V : Config) (hV : Nondegenerate V)
    (hI : InteriorAtZero V) (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hvar : InteriorFirstVariation V p c) :
    ∀ i j, j ≠ i → 0 < (p i).coeff j := by
  obtain ⟨w, hw, hws, hwV⟩ := hI
  have hI' : InteriorAtZero V := ⟨w, hw, hws, hwV⟩
  have hr := interior_vertex_ne_zero V hV hI'
  have hheight : ∀ i, 0 < (p i).height :=
    fun i => interior_height_pos V hV hI' i (p i)
  have hrad : RadialVariation V p c :=
    radial_of_directional_variation V p c hr (fun j => hvar j (V j))
  have hrows := projection_rows_have_two_positive V p c hr hc1 hrad
  have hcols : TwoPositiveColumns p := fun j =>
    full_variation_column_has_two_positive V hV p c hc0 hc1 hr hrad j (hvar j)
  have hstress := interior_crossStress_pos V hV w hw hws hwV p c hheight hrows hvar
  exact full_support_of_pair_variation V hV p w (fun j => (hw j).le) hws hwV
    c hc0 hr hrows hcols (fun i j _ => add_pos (hw i) (hw j))
    (fun i j _ => hvar j (V i - V j))
    (extraZeros_intersect_of_crossStress_pos p hstress)

theorem facet_stationary_supports_full (V : Config) (hV : Nondegenerate V)
    (a : Fin 4) (w : Fin 4 → ℝ) (hwa : w a = 0)
    (hw : ∀ j, j ≠ a → 0 < w j) (hws : (∑ j, w j) = 1)
    (hwV : (∑ j, w j • V j) = 0)
    (E : Submodule ℝ E3) (hE : ∀ j, j ≠ a → V j ∈ E) (_ha : V a ∉ E)
    (p : (i : Fin 4) → FaceProjection V i) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) (hvar : FacetFirstVariation V a E p c) :
    ∀ i j, j ≠ i → 0 < (p i).coeff j := by
  have hwall := facet_weights_nonneg a w hwa hw
  have hr := facet_vertex_ne_zero V hV a w hw hws hwV
  have hrad := facet_radial_variation V a E hE p c hr hvar
  have hrows := projection_rows_have_two_positive V p c hr hc1 hrad
  have hcols := facet_columns_have_two_positive V hV a w hwa hw hws hwV
    E hE p c hc0 hc1 hr hrad hvar
  have hbasecoeff := (facet_projection_base_coeff V hV a w hwa hw hws hwV (p a)).1
  have hbase : ∀ j, j ≠ a → 0 < (p a).coeff j := by
    intro j hja
    rw [hbasecoeff]
    exact hw j hja
  obtain ⟨i, hia, hih⟩ := positive_column_term V p c hc0 hr hrad a
  have hmixed := mixed_crossStress_pos V hV a w hwa hw hws hwV p c hrows i hia hih
    (fun U => hvar a U (Or.inl rfl))
  have hpair := facet_pair_variation V a E hE p c hbase hvar
  have hweights : ∀ i j, ExtraZero p i j → 0 < w i + w j := by
    intro i j hij
    have hia' : i ≠ a := by
      intro h
      subst i
      have hp := hbase j (Ne.symm hij.1)
      rw [hij.2] at hp
      exact (lt_irrefl 0) hp
    exact add_pos_of_pos_of_nonneg (hw i hia') (hwall j)
  exact full_support_of_pair_variation V hV p w hwall hws hwV c hc0 hr
    hrows hcols hweights hpair (extraZeros_intersect_of_mixedStress p a hbase hmixed)

theorem interior_maximum_eq_plane (V : Config) (hV : Nondegenerate V)
    (hI : InteriorAtZero V) (hmax : NormalizedMaximum V) :
    closedFaceSum V 0 = planeFaceSum V 0 := by
  classical
  let p : (i : Fin 4) → FaceProjection V i :=
    fun i => Classical.choice (exists_faceProjection V i)
  obtain ⟨hc0, hc1, hvar⟩ := first_variation_interior V hV hI hmax p
  have hfull := interior_stationary_supports_full V hV hI p (closedRatio V) hc0 hc1 hvar
  apply Finset.sum_congr rfl
  intro i _
  exact (p i).full_eq_plane (hfull i)

theorem facet_maximum_eq_plane (V : Config) (hV : Nondegenerate V)
    (hF : FacetAtZero V) (hmax : NormalizedMaximum V) :
    closedFaceSum V 0 = planeFaceSum V 0 := by
  classical
  obtain ⟨a, w, hwa, hw, hws, hwV⟩ := hF
  let p : (i : Fin 4) → FaceProjection V i :=
    fun i => Classical.choice (exists_faceProjection V i)
  obtain ⟨E, hE, ha, hc0, hc1, hvar⟩ :=
    first_variation_facet V hV a w hwa hw hws hwV hmax p
  have hfull := facet_stationary_supports_full V hV a w hwa hw hws hwV
    E hE ha p (closedRatio V) hc0 hc1 hvar
  apply Finset.sum_congr rfl
  intro i _
  exact (p i).full_eq_plane (hfull i)

end ShieldsKazarinoff
