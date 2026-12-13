module

public import ShieldsKazarinoff.PlanesAlgebra
public import ShieldsKazarinoff.PlanesCircle
public import ShieldsKazarinoff.PlanesRepair

/-!
# Apex margins for minimum-ball supports

The two-support margin comes from scalar coordinate bounds. The
three-support margin uses the angular estimate for a unit triple.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

/-- A supporting triangle whose circle center lies in its convex hull has a
good apex margin whenever the apex lies in the same closed circumball. -/
theorem three_support_apex_margin {V : Config} {m : PlaneModel V}
    (g : RepairGeometry V m) (r : RadialGeometry V g.data)
    (β : Fin 3 → ℝ) (hβ : ∀ i, 0 ≤ β i) (hβsum : 0 < ∑ i, β i)
    (hbalance : ∑ i, β i • g.data.baseUnit i = 0)
    (hinside : ‖V (Fin.last 3) - r.center‖ ≤ r.radius) :
    kappa * m.slack (Fin.last 3) (V (Fin.last 3)) ≤
      ∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫ := by
  let S := ∑ i, g.data.baseUnit i
  let X := V (Fin.last 3) - r.center
  have hS : ‖S‖ ≤ 1 := unit_triple_sum_norm_le_one
    g.data.baseUnit g.data.baseUnit_norm β hβ hβsum hbalance
  have horth : ⟪S, g.data.axis⟫ = 0 := by
    simp [S, sum_inner, g.data.baseUnit_orthogonal]
  have hn : ‖S + kappa • g.data.axis‖ ≤ 3 := by
    have hsquare := norm_add_sq_real S (kappa • g.data.axis)
    simp only [real_inner_smul_right, horth, mul_zero, zero_mul,
      norm_smul, g.data.axis_norm, mul_one, Real.norm_eq_abs,
      sq_abs, kappa_sq, add_zero] at hsquare
    nlinarith [norm_nonneg S, norm_nonneg (S + kappa • g.data.axis)]
  have hnormprod : ‖X‖ * ‖S + kappa • g.data.axis‖ ≤ r.radius * 3 :=
    mul_le_mul hinside hn (norm_nonneg _) r.radius_pos.le
  have hinner := neg_le_of_abs_le (abs_real_inner_le_norm X (S + kappa • g.data.axis))
  rw [inner_add_right, real_inner_smul_right] at hinner
  rw [RadialGeometry.apex_height_formula g r, r.apex_radial_sum]
  change kappa * (-⟪X, g.data.axis⟫) ≤ 3 * r.radius + ⟪X, S⟫
  linarith

/-- Exact coordinate identities for a two-point support.  The scale allows the
normalization to unit minimum-ball radius to stay outside the theorem statement.
Every field is a scalar coordinate fact; no apex inequality is assumed. -/
structure TwoSupportCoordinates {V : Config} {m : PlaneModel V}
    (g : RepairGeometry V m) (r : RadialGeometry V g.data) where
  scale : ℝ
  scale_pos : 0 < scale
  c : ℝ
  p : ℝ
  t : ℝ
  d : ℝ
  q : ℝ
  x : ℝ
  y : ℝ
  p_pos : 0 < p
  q_nonneg : 0 ≤ q
  t_nonneg : 0 ≤ t
  base_circle : c ^ 2 + p ^ 2 + 2 * p * t = 1
  apex_circle : d ^ 2 + q ^ 2 + 2 * q * t ≤ 1
  unit_angle : x ^ 2 + y ^ 2 = 1
  radius_eq : r.radius = scale * Real.sqrt (1 + t ^ 2)
  altitude_eq : m.slack (Fin.last 3) (V (Fin.last 3)) = scale * q * y
  numerator_eq :
    r.radius * (∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫) =
      scale ^ 2 * (3 - p * t - c * d - (p + 3 * t) * q * x)

theorem two_support_apex_margin {V : Config} {m : PlaneModel V}
    (g : RepairGeometry V m) (r : RadialGeometry V g.data)
    (c : TwoSupportCoordinates g r) :
    kappa * m.slack (Fin.last 3) (V (Fin.last 3)) ≤
      ∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫ := by
  apply (mul_le_mul_iff_left₀ r.radius_pos).mp
  calc
    (kappa * m.slack (Fin.last 3) (V (Fin.last 3))) * r.radius =
        c.scale ^ 2 * (kappa * Real.sqrt (1 + c.t ^ 2) * c.q * c.y) := by
      rw [c.altitude_eq, c.radius_eq]
      ring
    _ ≤ c.scale ^ 2 *
        (3 - c.p * c.t - c.c * c.d - (c.p + 3 * c.t) * c.q * c.x) :=
      mul_le_mul_of_nonneg_left
        (two_support_selection c.p_pos c.q_nonneg c.t_nonneg
          c.base_circle c.apex_circle c.unit_angle) (sq_nonneg c.scale)
    _ = (∑ i : Fin 3, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫) * r.radius := by
      rw [← c.numerator_eq]
      ring

end ShieldsKazarinoff
