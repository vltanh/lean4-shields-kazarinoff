module

public import ShieldsKazarinoff.PlanesRadial
public import ShieldsKazarinoff.PlanesSelection
public import ShieldsKazarinoff.PlanesBall

/-!
# Coordinates for antipodal minimum-ball support

Inner products with an orthonormal frame give the intrinsic coordinates.
-/

@[expose] public section

noncomputable section
open Set Finset Module
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

structure TwoSupportAxisData (V : Config) where
  center : E3
  radius : ℝ
  radius_pos : 0 < radius
  axis : E3
  axis_norm : ‖axis‖ = 1
  first : V 0 = center - radius • axis
  second : V 1 = center + radius • axis
  contains : ∀ i, ‖V i - center‖ ≤ radius

namespace TwoSupportAxisData

def point {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) : E3 :=
  b.radius⁻¹ • (V i - b.center)
def longitudinal {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) : ℝ :=
  ⟪b.point i, b.axis⟫
def transverse {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) : E3 :=
  b.point i - b.longitudinal i • b.axis
def transverseRadius {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) : ℝ :=
  ‖b.transverse i‖
def circleParameter {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) : ℝ :=
  (1 - b.longitudinal i ^ 2 - b.transverseRadius i ^ 2) /
    (2 * b.transverseRadius i)

lemma radius_smul_point {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) :
    b.radius • b.point i = V i - b.center := by
  simp [point, smul_smul, ne_of_gt b.radius_pos]

lemma norm_point_le_one {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) :
    ‖b.point i‖ ≤ 1 := by
  rw [point, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.radius_pos)]
  calc
    b.radius⁻¹ * ‖V i - b.center‖ ≤ b.radius⁻¹ * b.radius :=
      mul_le_mul_of_nonneg_left (b.contains i) (inv_pos.mpr b.radius_pos).le
    _ = 1 := inv_mul_cancel₀ (ne_of_gt b.radius_pos)

lemma transverse_orthogonal {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) :
    ⟪b.transverse i, b.axis⟫ = 0 := by
  simp [transverse, longitudinal, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, b.axis_norm]

lemma longitudinal_sq_add_transverse_sq {V : Config} (b : TwoSupportAxisData V) (i : Fin 4) :
    b.longitudinal i ^ 2 + b.transverseRadius i ^ 2 = ‖b.point i‖ ^ 2 := by
  have h := norm_sub_sq_real (b.point i) (b.longitudinal i • b.axis)
  simp only [norm_smul, Real.norm_eq_abs, b.axis_norm, mul_one, sq_abs,
    real_inner_smul_right] at h
  change b.transverseRadius i ^ 2 = ‖b.point i‖ ^ 2 -
    2 * (b.longitudinal i * b.longitudinal i) + b.longitudinal i ^ 2 at h
  nlinarith only [h]

lemma face_axis {V : Config} (b : TwoSupportAxisData V) (m : PlaneModel V)
    (i : Fin 4) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    ⟪m.normal i, b.axis⟫ = 0 ∧ ⟪m.normal i, b.center⟫ = m.level i := by
  have h0 := m.facet_eq i 0 (Ne.symm hi0)
  have h1 := m.facet_eq i 1 (Ne.symm hi1)
  rw [b.first, inner_sub_right, real_inner_smul_right] at h0
  rw [b.second, inner_add_right, real_inner_smul_right] at h1
  have hmul : b.radius * ⟪m.normal i, b.axis⟫ = 0 := by linarith
  have he : ⟪m.normal i, b.axis⟫ = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (ne_of_gt b.radius_pos)
  exact ⟨he, by linarith⟩

lemma transverseRadius_pos {V : Config} (b : TwoSupportAxisData V) (m : PlaneModel V)
    (i : Fin 4) (hi0 : i ≠ 0) (hi1 : i ≠ 1) : 0 < b.transverseRadius i := by
  apply norm_pos_iff.mpr
  intro hz
  have hpoint : b.point i = b.longitudinal i • b.axis := sub_eq_zero.mp hz
  obtain ⟨he, hC⟩ := b.face_axis m i hi0 hi1
  have hvi := b.radius_smul_point i
  rw [hpoint, smul_smul] at hvi
  have hinner := congrArg (fun X : E3 => ⟪m.normal i, X⟫) hvi
  simp only [real_inner_smul_right, inner_sub_right, he, mul_zero, hC] at hinner
  have hstrict := m.opposite_strict i
  linarith

lemma parameter_nonneg {V : Config} (b : TwoSupportAxisData V) {i : Fin 4}
    (hp : 0 < b.transverseRadius i) : 0 ≤ b.circleParameter i := by
  have hn := b.norm_point_le_one i
  have hs := b.longitudinal_sq_add_transverse_sq i
  apply div_nonneg
  · nlinarith [norm_nonneg (b.point i)]
  · positivity

lemma parameter_circle {V : Config} (b : TwoSupportAxisData V) {i : Fin 4}
    (hp : 0 < b.transverseRadius i) :
    b.longitudinal i ^ 2 + b.transverseRadius i ^ 2 +
      2 * b.transverseRadius i * b.circleParameter i = 1 := by
  dsimp [circleParameter]
  field_simp [ne_of_gt hp]
  ring

/-- Construct all scalar data for the base with the smaller circle parameter. -/
theorem ordered_coordinates {V : Config} (hV : Nondegenerate V) (b : TwoSupportAxisData V)
    (horder : b.circleParameter 2 ≤ b.circleParameter 3) :
    ∃ g : RepairGeometry V (geometricPlaneModel V hV),
      ∃ r : RadialGeometry V g.data, Nonempty (TwoSupportCoordinates g r) := by
  let m := geometricPlaneModel V hV
  obtain ⟨g⟩ := exists_repairGeometry V hV
  let r := g.radialGeometry
  let c := b.longitudinal 2
  let p := b.transverseRadius 2
  let t := b.circleParameter 2
  let d := b.longitudinal 3
  let q := b.transverseRadius 3
  let u := b.circleParameter 3
  have hp : 0 < p := b.transverseRadius_pos m 2 (by decide) (by decide)
  have hq : 0 < q := b.transverseRadius_pos m 3 (by decide) (by decide)
  have ht : 0 ≤ t := b.parameter_nonneg hp
  have hcircle : c ^ 2 + p ^ 2 + 2 * p * t = 1 := b.parameter_circle hp
  have hcircleD : d ^ 2 + q ^ 2 + 2 * q * u = 1 := b.parameter_circle hq
  have hDcircle : d ^ 2 + q ^ 2 + 2 * q * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left horder (by positivity : 0 ≤ 2 * q)
    nlinarith only [h, hcircleD]
  let E := b.axis
  let M := p⁻¹ • b.transverse 2
  let N := g.data.axis
  have hE : ‖E‖ = 1 := b.axis_norm
  have hM : ‖M‖ = 1 := by
    dsimp only [M]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      show ‖b.transverse 2‖ = p from rfl]
    exact inv_mul_cancel₀ hp.ne'
  have hN : ‖N‖ = 1 := g.data.axis_norm
  have hME : ⟪M, E⟫ = 0 := by
    simp [M, E, real_inner_smul_left, b.transverse_orthogonal]
  have hEN : ⟪E, N⟫ = 0 := by
    obtain ⟨h, _⟩ := b.face_axis m 3 (by decide) (by decide)
    change ⟪b.axis, g.data.axis⟫ = 0
    rw [g.axis_base_normal, real_inner_comm (m.normal (Fin.last 3)) b.axis]
    exact h
  have hCN : ⟪N, b.center⟫ = m.level (Fin.last 3) := by
    obtain ⟨_, h⟩ := b.face_axis m 3 (by decide) (by decide)
    simpa [N, g.axis_base_normal] using h
  have hXN : ⟪b.point 2, N⟫ = 0 := by
    have hbase := m.facet_eq (Fin.last 3) 2 (by decide)
    rw [← g.axis_base_normal] at hbase
    simp only [TwoSupportAxisData.point, real_inner_smul_left, inner_sub_left]
    rw [real_inner_comm N (V 2), real_inner_comm N b.center, hbase, hCN]
    ring
  have hMN : ⟪M, N⟫ = 0 := by
    simp only [M, TwoSupportAxisData.transverse, real_inner_smul_left, inner_sub_left]
    rw [hXN, show ⟪b.axis, N⟫ = 0 from hEN, mul_zero, sub_zero, mul_zero]
  have hEN' : ⟪N, E⟫ = 0 := (real_inner_comm E N).trans hEN
  have hEM : ⟪E, M⟫ = 0 := (real_inner_comm M E).trans hME
  have hNM : ⟪N, M⟫ = 0 := (real_inner_comm M N).trans hMN
  have hon : Orthonormal ℝ (![E, M, N] : Fin 3 → E3) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [real_inner_self_eq_norm_sq, hE, hM, hN, hME, hEM, hEN, hEN', hMN, hNM]
  let B : OrthonormalBasis (Fin 3) ℝ E3 := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E3])).ge
  have hparseval (X : E3) : ‖X‖ ^ 2 =
      ⟪X, E⟫ ^ 2 + ⟪X, M⟫ ^ 2 + ⟪X, N⟫ ^ 2 := by
    have h := B.sum_inner_mul_inner X X
    simpa [B, Fin.sum_univ_three, real_inner_comm E X, real_inner_comm M X,
      real_inner_comm N X, real_inner_self_eq_norm_sq, pow_two] using h.symm
  let x := ⟪b.point 3, M⟫ / q
  let y := -⟪b.point 3, N⟫ / q
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have hpv := hparseval (b.point 3)
    have hsplit := b.longitudinal_sq_add_transverse_sq 3
    change ‖b.point 3‖ ^ 2 = d ^ 2 + ⟪b.point 3, M⟫ ^ 2 + ⟪b.point 3, N⟫ ^ 2 at hpv
    dsimp [x, y]
    field_simp [ne_of_gt hq]
    nlinarith only [hpv, hsplit]
  have hpoint2 : b.point 2 = c • E + p • M := by
    dsimp [M]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hp), one_smul]
    dsimp [TwoSupportAxisData.transverse, c, E]
    abel
  let Q := b.center - (b.radius * t) • M
  let ρ := b.radius * Real.sqrt (1 + t ^ 2)
  have hρ : 0 < ρ := mul_pos b.radius_pos (Real.sqrt_pos.mpr (by positivity))
  have hQplane : Q ∈ (supportingPlane V (Fin.last 3) : Set E3) := by
    rw [m.plane_eq]
    change ⟪m.normal (Fin.last 3), Q⟫ = m.level (Fin.last 3)
    rw [← g.axis_base_normal]
    change ⟪N, b.center - (b.radius * t) • M⟫ = m.level (Fin.last 3)
    rw [inner_sub_right, real_inner_smul_right, hNM, mul_zero, sub_zero, hCN]
  have hQ0 : Q - V 0 = b.radius • (E - t • M) := by rw [b.first]; dsimp [Q, E]; module
  have hQ1 : Q - V 1 = b.radius • (-E - t • M) := by rw [b.second]; dsimp [Q, E]; module
  have hV2 : V 2 = b.center + b.radius • (c • E + p • M) := by
    have h := b.radius_smul_point 2
    rw [hpoint2] at h
    rw [eq_sub_iff_add_eq] at h
    simpa [add_comm] using h.symm
  have hQ2 : Q - V 2 = b.radius • (-c • E - (p + t) • M) := by
    rw [hV2]
    dsimp [Q]
    module
  have hρsq : ρ ^ 2 = b.radius ^ 2 * (1 + t ^ 2) := by
    dsimp [ρ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hQc : ∀ i : Fin 3, dist Q (V i.castSucc) = ρ := by
    intro i
    have hsq : dist Q (V i.castSucc) ^ 2 = ρ ^ 2 := by
      fin_cases i
      · change dist Q (V 0) ^ 2 = ρ ^ 2
        rw [dist_eq_norm, hQ0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_sub_sq_real]
        simp only [norm_smul, hE, hM, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, hEM, mul_zero, zero_mul, mul_one]
        rw [hρsq]
        ring
      · change dist Q (V 1) ^ 2 = ρ ^ 2
        rw [dist_eq_norm, hQ1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_sub_sq_real]
        simp only [norm_neg, norm_smul, hE, hM, Real.norm_eq_abs, sq_abs,
          inner_neg_left, real_inner_smul_right, hEM, mul_zero, neg_zero, zero_mul, mul_one]
        rw [hρsq]
        ring
      · change dist Q (V 2) ^ 2 = ρ ^ 2
        rw [dist_eq_norm, hQ2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_sub_sq_real]
        simp only [norm_smul, hE, hM, Real.norm_eq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hEM, mul_zero, zero_mul, mul_one]
        rw [hρsq]
        nlinarith only [congrArg (fun z : ℝ => b.radius ^ 2 * z) hcircle]
    nlinarith [dist_nonneg (x := Q) (y := V i.castSucc)]
  obtain ⟨hQ, hRadius⟩ := RepairGeometry.circle_identification hV g hQplane hQc
  have hheight : m.slack (Fin.last 3) (V (Fin.last 3)) = b.radius * q * y := by
    have hYN := congrArg (fun X : E3 => ⟪N, X⟫) (b.radius_smul_point 3)
    simp only [real_inner_smul_right, inner_sub_right, hCN] at hYN
    rw [real_inner_comm (b.point 3) N] at hYN
    change m.level (Fin.last 3) - ⟪m.normal (Fin.last 3), V 3⟫ = _
    rw [← g.axis_base_normal]
    change m.level (Fin.last 3) - ⟪N, V 3⟫ = b.radius * q * y
    calc
      _ = -(b.radius * ⟪b.point 3, N⟫) := by linarith only [hYN]
      _ = _ := by
        change -(b.radius * ⟪b.point 3, N⟫) = b.radius * q * (-⟪b.point 3, N⟫ / q)
        field_simp [hq.ne']
  have hDx : ⟪b.point 3, M⟫ = q * x := by dsimp [x]; field_simp [ne_of_gt hq]
  have hDd : ⟪b.point 3, E⟫ = d := rfl
  have hD : V 3 = b.center + b.radius • b.point 3 := by
    have h := b.radius_smul_point 3
    rw [eq_sub_iff_add_eq] at h
    simpa [add_comm] using h.symm
  have hnum : g.radialRadius *
      (∑ i, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫) =
      b.radius ^ 2 * (3 - p * t - c * d - (p + 3 * t) * q * x) := by
    have heq : g.radialRadius *
        (∑ i, ⟪V (Fin.last 3) - V i.castSucc, g.data.baseUnit i⟫) =
        ∑ i : Fin 3, ⟪V 3 - V i.castSucc, Q - V i.castSucc⟫ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← real_inner_smul_right, ← g.radial_identity, hQ]
      rfl
    rw [heq, Fin.sum_univ_three]
    change ⟪V 3 - V 0, Q - V 0⟫ + ⟪V 3 - V 1, Q - V 1⟫ +
      ⟪V 3 - V 2, Q - V 2⟫ = _
    rw [hQ0, hQ1, hQ2]
    have hD0 : V 3 - V 0 = b.radius • (b.point 3 + E) := by
      rw [hD, b.first]
      dsimp [E]
      module
    have hD1 : V 3 - V 1 = b.radius • (b.point 3 - E) := by
      rw [hD, b.second]
      dsimp [E]
      module
    have hD2 : V 3 - V 2 = b.radius • (b.point 3 - c • E - p • M) := by
      rw [hD, hV2]
      module
    rw [hD0, hD1, hD2]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_left, inner_add_right, inner_sub_right, inner_neg_right,
      inner_neg_left, hDd, hDx, real_inner_self_eq_norm_sq, hE, hM, hEM, hME,
      mul_zero, zero_mul, neg_zero, one_pow]
    nlinarith only [congrArg (fun z : ℝ => b.radius ^ 2 * z) hcircle]
  exact ⟨g, r, ⟨{
    scale := b.radius
    scale_pos := b.radius_pos
    c := c
    p := p
    t := t
    d := d
    q := q
    x := x
    y := y
    p_pos := hp
    q_nonneg := hq.le
    t_nonneg := ht
    base_circle := hcircle
    apex_circle := hDcircle
    unit_angle := hxy
    radius_eq := hRadius
    altitude_eq := hheight
    numerator_eq := hnum }⟩⟩

def swapLastTwo {V : Config} (b : TwoSupportAxisData V) :
    TwoSupportAxisData (V ∘ Equiv.swap 2 3) where
  center := b.center
  radius := b.radius
  radius_pos := b.radius_pos
  axis := b.axis
  axis_norm := b.axis_norm
  first := by
    change V (Equiv.swap (2 : Fin 4) 3 0) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2)
      (by decide : (0 : Fin 4) ≠ 3)]
    exact b.first
  second := by
    change V (Equiv.swap (2 : Fin 4) 3 1) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2)
      (by decide : (1 : Fin 4) ≠ 3)]
    exact b.second
  contains := fun i => b.contains (Equiv.swap 2 3 i)

theorem coordinates_after_exchange {V : Config} (hV : Nondegenerate V)
    (b : TwoSupportAxisData V) :
    ∃ e : Equiv.Perm (Fin 4), ∃ m : PlaneModel (V ∘ e),
      ∃ g : RepairGeometry (V ∘ e) m, ∃ r : RadialGeometry (V ∘ e) g.data,
        Nonempty (TwoSupportCoordinates g r) := by
  by_cases h : b.circleParameter 2 ≤ b.circleParameter 3
  · obtain ⟨g, r, c⟩ := ordered_coordinates hV b h
    exact ⟨Equiv.refl _, geometricPlaneModel V hV, g, r, c⟩
  · let e : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hV' : Nondegenerate (V ∘ e) := AffineIndependent.comp_embedding e.toEmbedding hV
    have horder : b.swapLastTwo.circleParameter 2 ≤ b.swapLastTwo.circleParameter 3 := by
      change b.circleParameter (Equiv.swap 2 3 2) ≤ b.circleParameter (Equiv.swap 2 3 3)
      simpa using (le_of_not_ge h)
    obtain ⟨g, r, c⟩ := ordered_coordinates hV' b.swapLastTwo horder
    exact ⟨e, geometricPlaneModel (V ∘ e) hV', g, r, c⟩

end TwoSupportAxisData

lemma exists_perm_first_two (a b : Fin 4) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = b := by
  let e₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  let k := e₀.symm b
  have hk : k ≠ 0 := by
    intro h
    have heq : b = a := by
      have := congrArg e₀ h
      simpa [k, e₀] using this
    exact hab heq.symm
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 1 k).trans e₀
  refine ⟨e, ?_, ?_⟩
  · change e₀ (Equiv.swap 1 k 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (Ne.symm hk)]
    simp [e₀]
  · change e₀ (Equiv.swap 1 k 1) = b
    rw [Equiv.swap_apply_left]
    simp [k]

theorem two_support_axis_data (V : Config) (hV : Nondegenerate V)
    (s : BallSupport V) (hcard : s.indices.card = 2) :
    ∃ e : Equiv.Perm (Fin 4), Nonempty (TwoSupportAxisData (V ∘ e)) := by
  classical
  obtain ⟨a, b, hab, hindices⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨e, he0, he1⟩ := exists_perm_first_two a b hab
  let U : Config := V ∘ e
  let w : Fin 4 → ℝ := s.weight ∘ e
  let R := enclosingRadius V s.center
  have hR : 0 < R := enclosingRadius_pos V hV s.center
  have hw0 : 0 < w 0 := by
    apply (s.mem_indices (e 0)).mp
    simp [hindices, he0]
  have hw1 : 0 < w 1 := by
    apply (s.mem_indices (e 1)).mp
    simp [hindices, he1]
  have hwz : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → w j = 0 := by
    intro j hj0 hj1
    apply s.weight_eq_zero_of_not_mem
    rw [hindices]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      exact hj0 (e.injective (h.trans he0.symm))
    · intro h
      exact hj1 (e.injective (h.trans he1.symm))
  have hw2 : w 2 = 0 := hwz 2 (by decide) (by decide)
  have hw3 : w 3 = 0 := hwz 3 (by decide) (by decide)
  have hws : w 0 + w 1 = 1 := by
    have h := (Equiv.sum_comp e s.weight).trans s.weight_sum
    change (∑ j, w j) = 1 at h
    simpa [Fin.sum_univ_succ, hw2, hw3] using h
  have hwcomb : w 0 • U 0 + w 1 • U 1 = s.center := by
    have h := (Equiv.sum_comp e (fun j => s.weight j • V j)).trans s.combination
    change (∑ j, w j • U j) = s.center at h
    simpa [Fin.sum_univ_succ, hw2, hw3] using h
  have hA : ‖U 0 - s.center‖ = R := by
    change ‖V (e 0) - s.center‖ = enclosingRadius V s.center
    rw [norm_sub_rev, ← dist_eq_norm]
    exact s.boundary (e 0) hw0
  have hB : ‖U 1 - s.center‖ = R := by
    change ‖V (e 1) - s.center‖ = enclosingRadius V s.center
    rw [norm_sub_rev, ← dist_eq_norm]
    exact s.boundary (e 1) hw1
  let u₀ := R⁻¹ • (U 0 - s.center)
  let u₁ := R⁻¹ • (U 1 - s.center)
  have hu0 : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hA]
    exact inv_mul_cancel₀ hR.ne'
  have hu1 : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hB]
    exact inv_mul_cancel₀ hR.ne'
  have hbalance : w 0 • u₀ + w 1 • u₁ = 0 := by
    have hraw : w 0 • (U 0 - s.center) + w 1 • (U 1 - s.center) = 0 := by
      rw [smul_sub, smul_sub]
      calc
        w 0 • U 0 - w 0 • s.center + (w 1 • U 1 - w 1 • s.center) =
            (w 0 • U 0 + w 1 • U 1) - (w 0 + w 1) • s.center := by module
        _ = 0 := by rw [hwcomb, hws, one_smul, sub_self]
    have h := congrArg (fun X : E3 => R⁻¹ • X) hraw
    simpa [u₀, u₁, smul_add, smul_smul, mul_comm] using h
  have hanti := balanced_two_units_antipodal hw0.le hw1.le (by rw [hws]; norm_num)
    hu0 hu1 hbalance
  have hRu0 : R • u₀ = U 0 - s.center := by simp [u₀, smul_smul, ne_of_gt hR]
  have hRu1 : R • u₁ = U 1 - s.center := by simp [u₁, smul_smul, ne_of_gt hR]
  have hfirst : U 0 = s.center - R • u₁ := by
    have hz : u₀ = -u₁ := eq_neg_of_add_eq_zero_left hanti
    rw [hz, smul_neg] at hRu0
    calc
      U 0 = s.center + (U 0 - s.center) := by abel
      _ = s.center - R • u₁ := by rw [← hRu0]; abel
  have hsecond : U 1 = s.center + R • u₁ := by rw [hRu1]; abel
  refine ⟨e, ⟨{
    center := s.center
    radius := R
    radius_pos := hR
    axis := u₁
    axis_norm := hu1
    first := hfirst
    second := hsecond
    contains := ?_ }⟩⟩
  intro j
  change ‖V (e j) - s.center‖ ≤ enclosingRadius V s.center
  rw [norm_sub_rev, ← dist_eq_norm]
  exact dist_le_enclosingRadius V s.center (e j)

end ShieldsKazarinoff
