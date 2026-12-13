import ShieldsKazarinoff.TransferSupport

/-!
# Universal transfer from supporting planes to closed faces

Source-only draft.  This file has no admitted proof steps of its own.
All modules remain uncompiled drafts; no compilation or elaboration has
been run.

The statements quantify over all nondegenerate configurations and all
points of their closed convex hull.  The compact maximum includes collapsed
and repeated-vertex configurations, which are handled by the separate
coplanar bound.  Boundary points are not excluded from the target.
-/

noncomputable section

open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff

/-- At a nondegenerate maximum above the edge bound, closed-face and
supporting-plane sums agree. -/
theorem nondegenerate_maximum_eq_plane (V : Config) (hV : Nondegenerate V)
    (hmax : NormalizedMaximum V)
    (hcritical : vertexSum V 0 ≤ kappa * closedFaceSum V 0) :
    closedFaceSum V 0 = planeFaceSum V 0 := by
  rcases zero_strata V hV hmax.1.1 with hE | hF | hI
  · exact (not_lt_of_ge hcritical (edge_closed_strict V hV hE)).elim
  · exact facet_maximum_eq_plane V hV hF hmax
  · exact interior_maximum_eq_plane V hV hI hmax

/-- Compactness gives the nonstrict normalized inequality for every
configuration, including degenerate ones. -/
theorem normalized_closed_bound_of_plane_bound
    (c : ℝ) (hc : 0 < c) (hck : c ≤ kappa) (hplane : PlaneBound c)
    (V : Config) (hV : V ∈ normalizedCarrier) :
    c * closedFaceSum V 0 ≤ 1 := by
  by_contra hbad
  have hbad' : 1 < c * closedFaceSum V 0 := lt_of_not_ge hbad
  obtain ⟨W, hW, hmax⟩ := isCompact_normalizedCarrier.exists_isMaxOn
    ⟨V, hV⟩ (continuous_closedFaceSum 0).continuousOn
  have hmaxW : NormalizedMaximum W := ⟨hW, hmax⟩
  have hbadW : 1 < c * closedFaceSum W 0 :=
    hbad'.trans_le (mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp hmax) V hV) hc.le)
  have hbadK : 1 < kappa * closedFaceSum W 0 :=
    hbadW.trans_le (mul_le_mul_of_nonneg_right hck (closedFaceSum_nonneg W 0))
  have hWnd : Nondegenerate W := by
    by_contra hdeg
    have hcop := coplanar_closed_bound W hdeg hW.1
    rw [hW.2] at hcop
    exact (not_lt_of_ge hcop) hbadK
  have heq := nondegenerate_maximum_eq_plane W hWnd hmaxW
    (by rw [hW.2]; exact hbadK.le)
  have hp := hplane W hWnd 0 hW.1
  rw [← heq, hW.2] at hp
  exact (not_lt_of_ge hp) hbadW

/-- Analytic closed-face transfer at every positive constant no larger
than the sharp coplanar constant. -/
theorem closed_bound_of_plane_bound
    (c : ℝ) (hc : 0 < c) (hck : c ≤ kappa) (hplane : PlaneBound c) :
    ClosedBound c := by
  intro V hV P hP
  have hR := vertexSum_pos V hV P
  let W := rescaleConfig (vertexSum V P)⁻¹ P V
  have hW : W ∈ normalizedCarrier := normalize_mem V P hP hR
  have hbound := normalized_closed_bound_of_plane_bound c hc hck hplane W hW
  have hscale : closedFaceSum W 0 = closedFaceSum V P / vertexSum V P := by
    simpa [W, div_eq_mul_inv, mul_comm] using
      closedFaceSum_rescale (vertexSum V P)⁻¹ (inv_nonneg.mpr hR.le) P P V
  rw [hscale, ← mul_div_assoc] at hbound
  simpa only [one_mul] using (div_le_iff₀ hR).mp hbound

theorem plane_bound_of_closed_bound
    (c : ℝ) (hc : 0 ≤ c) (hclosed : ClosedBound c) : PlaneBound c := by
  intro V hV P hP
  exact (mul_le_mul_of_nonneg_left (planeFaceSum_le_closedFaceSum V P) hc).trans
    (hclosed V hV P hP)

theorem closed_bound_iff_plane_bound
    (c : ℝ) (hc : 0 < c) (hck : c ≤ kappa) :
    ClosedBound c ↔ PlaneBound c :=
  ⟨plane_bound_of_closed_bound c hc.le, closed_bound_of_plane_bound c hc hck⟩

theorem normalized_closed_strict_of_strict_plane_bound
    (c : ℝ) (hc : 0 < c) (hck : c ≤ kappa) (hplane : StrictPlaneBound c)
    (V : Config) (hV : Nondegenerate V) (hVN : V ∈ normalizedCarrier) :
    c * closedFaceSum V 0 < 1 := by
  have hweakplane : PlaneBound c := fun W hW P hP => (hplane W hW P hP).le
  have hbound := normalized_closed_bound_of_plane_bound c hc hck hweakplane V hVN
  by_contra hnot
  have heq : c * closedFaceSum V 0 = 1 :=
    le_antisymm hbound (le_of_not_gt hnot)
  have hmax : NormalizedMaximum V := by
    refine ⟨hVN, ?_⟩
    intro W hW
    apply (mul_le_mul_left hc).mp
    rw [heq]
    exact normalized_closed_bound_of_plane_bound c hc hck hweakplane W hW
  have hcritical : vertexSum V 0 ≤ kappa * closedFaceSum V 0 := by
    rw [hVN.2, ← heq]
    exact mul_le_mul_of_nonneg_right hck (closedFaceSum_nonneg V 0)
  have hfaces := nondegenerate_maximum_eq_plane V hV hmax hcritical
  have hp := hplane V hV 0 hVN.1
  rw [← hfaces, hVN.2, heq] at hp
  exact (lt_irrefl 1) hp

/-- Strict transfer includes observation points on facets, edges, and
vertices; strictness of the supporting-plane hypothesis is assumed on
that same closed domain. -/
theorem strict_closed_bound_of_strict_plane_bound
    (c : ℝ) (hc : 0 < c) (hck : c ≤ kappa) (hplane : StrictPlaneBound c) :
    StrictClosedBound c := by
  intro V hV P hP
  have hR := vertexSum_pos V hV P
  let W := rescaleConfig (vertexSum V P)⁻¹ P V
  have hW : W ∈ normalizedCarrier := normalize_mem V P hP hR
  have hWnd : Nondegenerate W :=
    nondegenerate_rescale (vertexSum V P)⁻¹
      (inv_ne_zero (ne_of_gt hR)) P V hV
  have hbound := normalized_closed_strict_of_strict_plane_bound c hc hck hplane W hWnd hW
  have hscale : closedFaceSum W 0 = closedFaceSum V P / vertexSum V P := by
    simpa [W, div_eq_mul_inv, mul_comm] using
      closedFaceSum_rescale (vertexSum V P)⁻¹ (inv_nonneg.mpr hR.le) P P V
  rw [hscale, ← mul_div_assoc] at hbound
  simpa only [one_mul] using (div_lt_iff₀ hR).mp hbound

theorem strict_plane_bound_of_strict_closed_bound
    (c : ℝ) (hc : 0 ≤ c) (hclosed : StrictClosedBound c) : StrictPlaneBound c := by
  intro V hV P hP
  exact (mul_le_mul_of_nonneg_left (planeFaceSum_le_closedFaceSum V P) hc).trans_lt
    (hclosed V hV P hP)

theorem strict_closed_bound_iff_strict_plane_bound
    (c : ℝ) (hc : 0 < c) (hck : c ≤ kappa) :
    StrictClosedBound c ↔ StrictPlaneBound c :=
  ⟨strict_plane_bound_of_strict_closed_bound c hc.le,
    strict_closed_bound_of_strict_plane_bound c hc hck⟩

/-- Sharp-constant API used by the full theorem. -/
theorem closed_face_strict_of_plane_strict (hplane : StrictPlaneBound kappa) :
    StrictClosedBound kappa :=
  strict_closed_bound_of_strict_plane_bound kappa kappa_pos le_rfl hplane

end ShieldsKazarinoff
