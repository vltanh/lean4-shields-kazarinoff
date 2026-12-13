import ShieldsKazarinoff.Planes
import ShieldsKazarinoff.Transfer
import ShieldsKazarinoff.Sharpness

/-!
# Public theorem statements

Uncompiled research draft. The intended public statements and dependency
map are documented in `FORMALIZATION_STATUS.md`. No compiler, elaborator,
build, or CI has been run. These declarations must not be presented as
kernel-verified theorems.
-/

noncomputable section

open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff

/-- The unrestricted strict closed-face inequality, including boundary P. -/
theorem kazarinoff_closed_faces (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (2 * Real.sqrt 2) * (∑ i, Metric.infDist P (closedFace V i)) <
      ∑ i, dist P (V i) := by
  have hplane : StrictPlaneBound kappa := supporting_plane_strict
  exact closed_face_strict_of_plane_strict hplane V hV P hP

theorem strict_closed_bound : StrictClosedBound kappa := kazarinoff_closed_faces

theorem closed_bound : ClosedBound kappa := by
  intro V hV P hP
  exact (strict_closed_bound V hV P hP).le

/-- All and only coefficients at most 2√2 satisfy the universal inequality. -/
theorem closed_bound_iff (c : ℝ) : ClosedBound c ↔ c ≤ kappa := by
  constructor
  · intro h
    by_contra hbad
    exact no_larger_closed_constant c (lt_of_not_ge hbad) h
  · intro hc V hV P hP
    exact (mul_le_mul_of_nonneg_right hc (closedFaceSum_nonneg V P)).trans
      (closed_bound V hV P hP)

theorem strict_closed_bound_iff (c : ℝ) : StrictClosedBound c ↔ c ≤ kappa := by
  constructor
  · intro h
    apply (closed_bound_iff c).mp
    exact fun V hV P hP => (h V hV P hP).le
  · intro hc V hV P hP
    exact (mul_le_mul_of_nonneg_right hc (closedFaceSum_nonneg V P)).trans_lt
      (strict_closed_bound V hV P hP)

def InteriorClosedBound (c : ℝ) : Prop :=
  ∀ V : Config, Nondegenerate V → ∀ P ∈ interior (carrier V),
    c * closedFaceSum V P ≤ vertexSum V P

theorem interior_closed_bound_iff (c : ℝ) : InteriorClosedBound c ↔ c ≤ kappa := by
  constructor
  · intro h
    by_contra hbad
    obtain ⟨V, hV, P, hP, hstrict⟩ := sharpness_interior c (lt_of_not_ge hbad)
    exact (not_lt_of_ge (h V hV P hP)) hstrict
  · intro hc V hV P hP
    exact (closed_bound_iff c).mpr hc V hV P (interior_subset hP)

theorem optimal_closed_constant : IsGreatest {c : ℝ | ClosedBound c} kappa := by
  refine ⟨closed_bound, ?_⟩
  intro c hc
  exact (closed_bound_iff c).mp hc

theorem optimal_interior_constant : IsGreatest {c : ℝ | InteriorClosedBound c} kappa := by
  refine ⟨(interior_closed_bound_iff kappa).mpr le_rfl, ?_⟩
  intro c hc
  exact (interior_closed_bound_iff c).mp hc

end ShieldsKazarinoff
