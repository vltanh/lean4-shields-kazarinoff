import ShieldsKazarinoff.PlanesSelection
import ShieldsKazarinoff.PlanesSphere
import ShieldsKazarinoff.PlanesRadial
import ShieldsKazarinoff.PlanesTwoSupport

/-!
# Unrestricted strict supporting-plane theorem

Uncompiled draft.  This module assembles the complete dependency chain:
minimum-ball support classification, explicit coordinate constructions for
two and three supporting vertices, and the four-support circumcenter proof.
Every proof has a script and there are no admitted goals.  No compiler or
kernel check has been run, so elaboration and API corrections may be needed.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma faceVertices_comp_perm (V : Config) (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    faceVertices (V ∘ e) i = faceVertices V (e i) := by
  ext X
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, fun h => hj (e.injective h), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨e.symm j, ?_, ?_⟩
    · intro h
      apply hj
      simpa using congrArg e h
    · simp

lemma supportingPlane_comp_perm (V : Config) (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    supportingPlane (V ∘ e) i = supportingPlane V (e i) := by
  simp only [supportingPlane, faceVertices_comp_perm]

lemma planeFaceSum_comp_perm (V : Config) (e : Equiv.Perm (Fin 4)) (P : E3) :
    planeFaceSum (V ∘ e) P = planeFaceSum V P := by
  simp only [planeFaceSum, supportingPlane_comp_perm]
  exact Equiv.sum_comp e (fun j => Metric.infDist P (supportingPlane V j : Set E3))

lemma vertexSum_comp_perm (V : Config) (e : Equiv.Perm (Fin 4)) (P : E3) :
    vertexSum (V ∘ e) P = vertexSum V P :=
  Equiv.sum_comp e (fun j => dist P (V j))

lemma carrier_comp_perm (V : Config) (e : Equiv.Perm (Fin 4)) :
    carrier (V ∘ e) = carrier V := by
  have hrange : Set.range (V ∘ e) = Set.range V := by
    ext X
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp⟩
  simp only [carrier, hrange]

/-- Put the antipodal support at indices 0 and 1, express the other two
vertices in an orthonormal frame, and exchange them
so the circle parameter `t` of the chosen base is the smaller one.
The resulting identities are precisely `TwoSupportCoordinates`. -/
theorem two_support_coordinate_data (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 2) :
    ∃ e : Equiv.Perm (Fin 4), ∃ m : PlaneModel (V ∘ e),
      ∃ g : RepairGeometry (V ∘ e) m, ∃ r : RadialGeometry (V ∘ e) g.data,
        Nonempty (TwoSupportCoordinates g r) := by
  obtain ⟨e, ⟨b⟩⟩ := two_support_axis_data V hV s hcard
  have hVe : Nondegenerate (V ∘ e) := AffineIndependent.comp_embedding e.toEmbedding hV
  obtain ⟨f, m, g, r, c⟩ := TwoSupportAxisData.coordinates_after_exchange hVe b
  exact ⟨f.trans e, m, g, r, c⟩

/-- Order the three positive-weight support vertices as the base, choose
their circle center equal to the minimum-ball center, and use their support
weights for the radial balancing relation. -/
theorem three_support_coordinate_data (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 3) :
    ∃ e : Equiv.Perm (Fin 4), ∃ m : PlaneModel (V ∘ e),
      ∃ g : RepairGeometry (V ∘ e) m, ∃ r : RadialGeometry (V ∘ e) g.data,
        ∃ β : Fin 3 → ℝ, (∀ i, 0 ≤ β i) ∧ (0 < ∑ i, β i) ∧
          (∑ i, β i • g.data.baseUnit i) = 0 ∧
          ‖(V ∘ e) (Fin.last 3) - r.center‖ ≤ r.radius := by
  classical
  have hex : ∃ a : Fin 4, a ∉ s.indices := by
    by_contra! hn
    have hall : s.indices = Finset.univ := Finset.eq_univ_iff_forall.mpr hn
    simp [hall] at hcard
  obtain ⟨a, ha⟩ := hex
  have haweight : s.weight a = 0 := s.weight_eq_zero_of_not_mem ha
  have hindices : s.indices = Finset.univ.erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hja
      subst j
      exact ha hj
    · simp [hcard]
  let e : Equiv.Perm (Fin 4) := Equiv.swap (Fin.last 3) a
  let U : Config := V ∘ e
  let w : Fin 4 → ℝ := s.weight ∘ e
  have he : e (Fin.last 3) = a := by simp [e]
  have hU : Nondegenerate U := AffineIndependent.comp_embedding e.toEmbedding hV
  have hw : ∀ j, 0 ≤ w j := fun j => s.weight_nonneg (e j)
  have hws : (∑ j, w j) = 1 := (Equiv.sum_comp e s.weight).trans s.weight_sum
  have hwlast : w (Fin.last 3) = 0 := by simp [w, he, haweight]
  have hwcomb : (∑ j, w j • U j) = s.center := by
    change (∑ j, s.weight (e j) • V (e j)) = s.center
    exact (Equiv.sum_comp e (fun j => s.weight j • V j)).trans s.combination
  have hpositive : ∀ j : Fin 3, 0 < w j.castSucc := by
    intro j
    apply (s.mem_indices (e j.castSucc)).mp
    rw [hindices]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have hj : j.castSucc = Fin.last 3 := e.injective (heq.trans he.symm)
    exact (Fin.castSucc_ne_last j) hj
  let m := geometricPlaneModel U hU
  obtain ⟨g⟩ := exists_repairGeometry U hU
  let r := g.radialGeometry
  have hcenterface : s.center ∈ closedFace U (Fin.last 3) := by
    rw [← hwcomb]
    exact mem_closedFace_of_barycentric U (Fin.last 3) w hw hws hwlast
  have hcenterplane : s.center ∈ (supportingPlane U (Fin.last 3) : Set E3) :=
    convexHull_subset_affineSpan (faceVertices U (Fin.last 3)) hcenterface
  have hcircle : ∀ j : Fin 3,
      dist s.center (U j.castSucc) = enclosingRadius V s.center := by
    intro j
    exact s.boundary (e j.castSucc) (hpositive j)
  obtain ⟨hQ, hR⟩ := RepairGeometry.circle_identification hU g hcenterplane hcircle
  let β : Fin 3 → ℝ := fun j => w j.castSucc
  have hβsum : (∑ j, β j) = 1 := by
    rw [Fin.sum_univ_castSucc, hwlast, add_zero] at hws
    exact hws
  have hβcomb : (∑ j, β j • U j.castSucc) = s.center := by
    rw [Fin.sum_univ_castSucc, hwlast, zero_smul, add_zero] at hwcomb
    exact hwcomb
  have hbalance : (∑ j, β j • g.data.baseUnit j) = 0 := by
    have hscaled : g.radialRadius • (∑ j, β j • g.data.baseUnit j) = 0 := by
      calc
        g.radialRadius • (∑ j, β j • g.data.baseUnit j) =
            ∑ j, β j • (g.radialCenter - U j.castSucc) := by
          simp [Finset.smul_sum, g.radial_identity, smul_smul, mul_comm]
        _ = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            hβsum, one_smul, hβcomb, hQ, sub_self]
    exact (smul_eq_zero.mp hscaled).resolve_left (ne_of_gt g.radialRadius_pos)
  refine ⟨e, m, g, r, β, (fun j => hw j.castSucc), by rw [hβsum]; norm_num,
    hbalance, ?_⟩
  change ‖U (Fin.last 3) - g.radialCenter‖ ≤ g.radialRadius
  rw [hQ, hR, norm_sub_rev, ← dist_eq_norm]
  exact dist_le_enclosingRadius V s.center (e (Fin.last 3))

theorem two_support_plane_strict (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 2) (P : E3) (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P < vertexSum V P := by
  obtain ⟨e, m, g, r, ⟨c⟩⟩ := two_support_coordinate_data V hV s hcard
  have hPe : P ∈ carrier (V ∘ e) := by simpa [carrier_comp_perm] using hP
  have h := strict_plane_bound_of_repair g r (two_support_apex_margin g r c) hPe
  simpa only [planeFaceSum_comp_perm, vertexSum_comp_perm] using h

theorem three_support_plane_strict (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 3) (P : E3) (hP : P ∈ carrier V) :
    kappa * planeFaceSum V P < vertexSum V P := by
  obtain ⟨e, m, g, r, β, hβ, hβsum, hbalance, hinside⟩ :=
    three_support_coordinate_data V hV s hcard
  have hPe : P ∈ carrier (V ∘ e) := by simpa [carrier_comp_perm] using hP
  have h := strict_plane_bound_of_repair g r
    (three_support_apex_margin g r β hβ hβsum hbalance hinside) hPe
  simpa only [planeFaceSum_comp_perm, vertexSum_comp_perm] using h

/-- The unrestricted strict supporting-plane theorem, with a complete
uncompiled proof script. -/
theorem supporting_plane_strict (V : Config) (hV : Nondegenerate V) (P : E3)
    (hP : P ∈ carrier V) : kappa * planeFaceSum V P < vertexSum V P := by
  obtain ⟨s⟩ := exists_ballSupport V
  rcases s.cardinal_cases hV with htwo | hthree | hfour
  · exact two_support_plane_strict V hV s htwo P hP
  · exact three_support_plane_strict V hV s hthree P hP
  · exact four_support_plane_strict V hV s hfour P hP

theorem supporting_plane_bound (V : Config) (hV : Nondegenerate V) (P : E3)
    (hP : P ∈ carrier V) : kappa * planeFaceSum V P ≤ vertexSum V P :=
  (supporting_plane_strict V hV P hP).le

end ShieldsKazarinoff
