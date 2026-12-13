import ShieldsKazarinoff.ShieldsFacetRefinement
import ShieldsKazarinoff.ShieldsFacetNineQuarters
import ShieldsKazarinoff.OptimalEdgeFaceSharpnessBoundary
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The optimal unrestricted edge–face coefficient: exact target and bounds

This module defines the best universal coefficient from actual geometric
inequalities, proves that it is itself admissible, and supplies the bracket
`9/4 ≤ κ ≤ 5/2`. The upper bound holds even for strictly interior points.
The weak universal inequality has the same admissible constants on the
closed and strictly interior domains.

A later module, `OptimalEdgeFaceStrict`, drafts the compactness proof of
`9/4 < κ` with an unspecified uniform gap.  This module retains the weak
bracket as a dependency and for compatibility with its earlier interface.

`FiveHalvesTarget` is an OPEN target, not an established theorem. No theorem
below asserts its truth. The exact edge-supported optimum is available in
the imported boundary module. All source is an uncompiled draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.OptimalEdgeFace
open FiniteGeometry

/-- A coefficient for all points of all closed nondegenerate tetrahedra. -/
def UniversalBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    c * closedFaceSum V P ≤ edgeDistanceSum V P

/-- The analogous coefficient on the strictly interior domain. -/
def InteriorBound (c : ℝ) : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ interior (carrier V),
    c * closedFaceSum V P ≤ edgeDistanceSum V P

lemma universalBound_mono {c d : ℝ} (h : UniversalBound c) (hd : d ≤ c) :
    UniversalBound d := by
  intro V hV P hP
  exact (mul_le_mul_of_nonneg_right hd (closedFaceSum_nonneg V P)).trans (h V hV P hP)

lemma continuous_edge_sum_point (V : Config) : Continuous (edgeDistanceSum V) := by
  unfold edgeDistanceSum pairSum
  refine (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))).div_const 2
  by_cases hij : i ≠ j
  · simpa only [if_pos hij] using Metric.continuous_infDist_pt (segment ℝ (V i) (V j))
  · simpa only [if_neg hij] using (continuous_const : Continuous (fun _ : E3 => (0 : ℝ)))

lemma continuous_face_sum_point (V : Config) : Continuous (closedFaceSum V) := by
  unfold closedFaceSum
  exact continuous_finsetSum _ (fun i _ => Metric.continuous_infDist_pt (closedFace V i))

lemma carrier_interior_nonempty (V : Config) (hV : Nondegenerate V) :
    (interior (carrier V)).Nonempty := by
  let b : AffineBasis (Fin 4) ℝ E3 := SimplexGeneral.basis V hV (by simp [E3])
  exact ⟨Finset.univ.centroid ℝ b, b.centroid_mem_interior_convexHull⟩

lemma closure_interior_carrier (V : Config) (hV : Nondegenerate V) :
    closure (interior (carrier V)) = carrier V := by
  have hc : Convex ℝ (carrier V) := convex_convexHull ℝ (Set.range V)
  exact (hc.closure_interior_eq_closure_of_nonempty_interior
    (carrier_interior_nonempty V hV)).trans (isCompact_carrier V).isClosed.closure_eq

/-- The weak sharp-constant question is unchanged if boundary points are
excluded: continuity extends any interior bound to the whole tetrahedron. -/
theorem universalBound_iff_interiorBound (c : ℝ) : UniversalBound c ↔ InteriorBound c := by
  constructor
  · intro h V hV P hP
    exact h V hV P (interior_subset hP)
  · intro h V hV P hP
    let A : Set E3 := {Q | c * closedFaceSum V Q ≤ edgeDistanceSum V Q}
    have hclosed : IsClosed A :=
      isClosed_le (continuous_const.mul (continuous_face_sum_point V)) (continuous_edge_sum_point V)
    have hsub : interior (carrier V) ⊆ A := fun Q hQ => h V hV Q hQ
    have hclosure : closure (interior (carrier V)) ⊆ A := closure_minimal hsub hclosed
    rw [closure_interior_carrier V hV] at hclosure
    exact hclosure hP

def admissibleCoefficients : Set ℝ := {c | UniversalBound c}

/-- Defined from actual closed-edge and closed-face inequalities. -/
def optimalCoefficient : ℝ := sSup admissibleCoefficients

lemma coefficient_203_admissible : (203 / 100 : ℝ) ∈ admissibleCoefficients := by
  intro V hV P hP
  exact (shields_edge_face_203 V hV P hP).le

lemma coefficient_nine_quarters_admissible : (9 / 4 : ℝ) ∈ admissibleCoefficients := by
  intro V hV P hP
  exact shields_edge_face_nine_quarters V hV P hP

lemma admissible_nonempty : admissibleCoefficients.Nonempty :=
  ⟨9 / 4, coefficient_nine_quarters_admissible⟩

lemma admissible_bddAbove : BddAbove admissibleCoefficients := by
  refine ⟨5 / 2, ?_⟩
  intro c hc
  exact edge_face_universal_coefficient_le_five_halves c hc

theorem optimalCoefficient_lower : (9 / 4 : ℝ) ≤ optimalCoefficient :=
  le_csSup admissible_bddAbove coefficient_nine_quarters_admissible

theorem optimalCoefficient_upper : optimalCoefficient ≤ (5 / 2 : ℝ) :=
  csSup_le admissible_nonempty (fun c hc =>
    edge_face_universal_coefficient_le_five_halves c hc)

/-- The supremum coefficient is a valid weak universal coefficient.
This assertion does not imply that any tetrahedron attains equality. -/
theorem optimalCoefficient_admissible : UniversalBound optimalCoefficient := by
  intro V hV P hP
  have hF : 0 < closedFaceSum V P := closedFaceSum_pos V hV P hP
  have hbound : optimalCoefficient ≤ edgeDistanceSum V P / closedFaceSum V P := by
    apply csSup_le admissible_nonempty
    intro c hc
    exact (le_div_iff₀ hF).mpr (hc V hV P hP)
  exact (le_div_iff₀ hF).mp hbound

/-- The admissible constants form exactly the interval ending at κ. -/
theorem universalBound_iff_le_optimal (c : ℝ) : UniversalBound c ↔ c ≤ optimalCoefficient := by
  constructor
  · exact fun h => le_csSup admissible_bddAbove h
  · exact fun h => universalBound_mono optimalCoefficient_admissible h

theorem interiorBound_iff_le_optimal (c : ℝ) : InteriorBound c ↔ c ≤ optimalCoefficient := by
  rw [← universalBound_iff_interiorBound, universalBound_iff_le_optimal]

/-- The current global bracket, with an exact upper obstruction. -/
theorem optimalCoefficient_interval :
    (9 / 4 : ℝ) ≤ optimalCoefficient ∧ optimalCoefficient ≤ (5 / 2 : ℝ) :=
  ⟨optimalCoefficient_lower, optimalCoefficient_upper⟩

/-- OPEN: the proposed unrestricted optimal lower inequality. -/
def FiveHalvesTarget : Prop := UniversalBound (5 / 2)

/-- OPEN: the stronger strict version expected for every nondegenerate
tetrahedron. This is explicitly a target definition, not a proof. -/
def StrictFiveHalvesTarget : Prop :=
  ∀ (V : Config), Nondegenerate V → ∀ P ∈ carrier V,
    (5 / 2 : ℝ) * closedFaceSum V P < edgeDistanceSum V P

/-- What remains to identify κ: the lower target, since sharpness is proved.
This equivalence does not assert either side without a further proof. -/
theorem optimalCoefficient_eq_five_halves_iff :
    optimalCoefficient = (5 / 2 : ℝ) ↔ FiveHalvesTarget := by
  constructor
  · intro h
    simpa only [h, FiveHalvesTarget] using optimalCoefficient_admissible
  · intro h
    exact le_antisymm optimalCoefficient_upper
      ((universalBound_iff_le_optimal (5 / 2)).mp h)

theorem strict_target_implies_optimal (h : StrictFiveHalvesTarget) :
    optimalCoefficient = (5 / 2 : ℝ) := by
  apply optimalCoefficient_eq_five_halves_iff.mpr
  intro V hV P hP
  exact (h V hV P hP).le

end ShieldsKazarinoff.OptimalEdgeFace
