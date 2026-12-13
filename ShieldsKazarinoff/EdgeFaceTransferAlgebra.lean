import ShieldsKazarinoff.TransferAlgebra

/-!
# Algebra for the penalized closed-edge / closed-face transfer

Source-only Lean draft: this file has not been compiled or elaborated.
The endpoint-valid Gram obstruction is proved by the same two scalar row
operations as `gram_obstruction_scalar`, after proving positivity of the
shifted axial factor. The parameter `q` is the displacement beyond a segment
endpoint; it is not the vertex-radius penalty in the transfer argument.
There are no admitted goals or custom axioms.
-/

noncomputable section

namespace ShieldsKazarinoff

/-- The two strict barycentric inequalities force both the axial coefficient
to exceed the endpoint displacement and the barycentric coefficient to be
less than one. The displacement may vanish. -/
theorem edge_face_barycentric_bounds (s θ q : ℝ)
    (hθ : 0 < θ) (hq : 0 ≤ q)
    (hsθ : q < s * θ) (hupper : (1 + s) * θ < 1 + q) :
    q < s ∧ θ < 1 := by
  have hθ1 : θ < 1 := by nlinarith
  have hs : 0 < s := by
    by_contra h
    have hsle : s ≤ 0 := le_of_not_gt h
    have hprod : s * θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsle (le_of_lt hθ)
    linarith
  constructor
  · calc
      q < s * θ := hsθ
      _ < s * 1 := mul_lt_mul_of_pos_left hθ1 hs
      _ = s := mul_one s
  · exact hθ1

/-- Endpoint-valid Gram obstruction with a nonnegative axial displacement.

The extra term in row `i` is `L * vi * (v1*y1 + v2*y2 - q) + τ`.
The strict inequalities `q < vi`, positivity of the barycentric weights,
and their sum being one prove that this axial factor is positive.  Thus
the projection bounds force both Gram differences to be positive, and
two exact row operations give the contradiction.

As in `gram_obstruction_scalar`, nonnegativity of `z1,z2` and positivity
of the individual Gram diagonal entries are not assumptions.
-/
theorem gram_obstruction_scalar_endpoint
    (g11 g12 g22 L v1 v2 y1 y2 z1 z2 τ q : ℝ)
    (hdet : 0 < g11 * g22 - g12 ^ 2)
    (hL : 0 < L) (hq : 0 ≤ q) (hv1 : q < v1) (hv2 : q < v2)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hys : y1 + y2 = 1)
    (hzs : z1 + z2 < 1) (hτ : 0 ≤ τ)
    (hrow1 : g11 * z1 + g12 * z2 =
      g11 * y1 + g12 * y2 +
        L * v1 * (v1 * y1 + v2 * y2 - q) + τ)
    (hrow2 : g12 * z1 + g22 * z2 =
      g12 * y1 + g22 * y2 +
        L * v2 * (v1 * y1 + v2 * y2 - q) + τ)
    (hbound1 : g11 * z1 + g12 * z2 < g11)
    (hbound2 : g12 * z1 + g22 * z2 < g22) : False := by
  have hv1pos : 0 < v1 := lt_of_le_of_lt hq hv1
  have hv2pos : 0 < v2 := lt_of_le_of_lt hq hv2
  have hwid : v1 * y1 + v2 * y2 - q =
      (v1 - q) * y1 + (v2 - q) * y2 := by
    linear_combination q * hys
  have hw : 0 < v1 * y1 + v2 * y2 - q := by
    rw [hwid]
    exact add_pos (mul_pos (sub_pos.mpr hv1) hy1)
      (mul_pos (sub_pos.mpr hv2) hy2)
  have hp1 : 0 < L * v1 * (v1 * y1 + v2 * y2 - q) := by
    exact mul_pos (mul_pos hL hv1pos) hw
  have hp2 : 0 < L * v2 * (v1 * y1 + v2 * y2 - q) := by
    exact mul_pos (mul_pos hL hv2pos) hw
  have h12_11 : g12 < g11 := by
    by_contra h
    have hge : 0 ≤ (g12 - g11) * y2 :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (le_of_lt hy2)
    have hsum : g11 * y1 + g12 * y2 = g11 + (g12 - g11) * y2 := by
      linear_combination g11 * hys
    linarith
  have h12_22 : g12 < g22 := by
    by_contra h
    have hge : 0 ≤ (g12 - g22) * y1 :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (le_of_lt hy1)
    have hsum : g12 * y1 + g22 * y2 = g22 + (g12 - g22) * y1 := by
      linear_combination g22 * hys
    linarith
  have hpositive : 0 <
      L * (v1 * y1 + v2 * y2 - q) *
        ((g22 - g12) * v1 + (g11 - g12) * v2) := by
    exact mul_pos (mul_pos hL hw)
      (add_pos (mul_pos (sub_pos.mpr h12_22) hv1pos)
        (mul_pos (sub_pos.mpr h12_11) hv2pos))
  have hnonnegative : 0 ≤ τ * ((g22 - g12) + (g11 - g12)) := by
    exact mul_nonneg hτ
      (le_of_lt (add_pos (sub_pos.mpr h12_22) (sub_pos.mpr h12_11)))
  have hnegative :
      (g11 * g22 - g12 ^ 2) * (z1 + z2 - y1 - y2) < 0 := by
    apply mul_neg_of_pos_of_neg hdet
    linarith
  have hid :
      (g11 * g22 - g12 ^ 2) * (z1 + z2 - y1 - y2) =
        L * (v1 * y1 + v2 * y2 - q) *
          ((g22 - g12) * v1 + (g11 - g12) * v2) +
        τ * ((g22 - g12) + (g11 - g12)) := by
    linear_combination (g22 - g12) * hrow1 + (g11 - g12) * hrow2
  linarith

end ShieldsKazarinoff
