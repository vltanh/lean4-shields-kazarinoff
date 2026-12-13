import ShieldsKazarinoff.Common

/-!
# Algebra used by the closed-face transfer

Source-only Lean draft: this file has not been compiled or elaborated.
The proofs in this file contain no admitted goals.  In particular the Gram
obstruction is proved by two scalar row operations, without a matrix inverse,
and the support classification is a graph argument, without enumerating a
finite collection of support matrices.
-/

noncomputable section

open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

/-- The scalar core of the boundary-valid Gram obstruction.

`g11`, `g12`, `g22` are the entries of a positive-definite Gram matrix;
`L = ‖A-B‖²`; `v1,v2` are the two positive axial coefficients; and
`y1,y2` are the positive coefficients of the foot on the opposite edge.
Only the determinant, not positivity of the individual diagonal entries,
is needed after the two strict projection bounds have been established.
Nonnegativity of `z1,z2` is also unnecessary for this algebraic step.
-/
theorem gram_obstruction_scalar
    (g11 g12 g22 L v1 v2 y1 y2 z1 z2 τ : ℝ)
    (hdet : 0 < g11 * g22 - g12 ^ 2)
    (hL : 0 < L) (hv1 : 0 < v1) (hv2 : 0 < v2)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hys : y1 + y2 = 1)
    (hzs : z1 + z2 < 1) (hτ : 0 ≤ τ)
    (hrow1 : g11 * z1 + g12 * z2 =
      g11 * y1 + g12 * y2 + L * v1 * (v1 * y1 + v2 * y2) + τ)
    (hrow2 : g12 * z1 + g22 * z2 =
      g12 * y1 + g22 * y2 + L * v2 * (v1 * y1 + v2 * y2) + τ)
    (hbound1 : g11 * z1 + g12 * z2 < g11)
    (hbound2 : g12 * z1 + g22 * z2 < g22) : False := by
  have hw : 0 < v1 * y1 + v2 * y2 := by positivity
  have hp1 : 0 < L * v1 * (v1 * y1 + v2 * y2) := by positivity
  have hp2 : 0 < L * v2 * (v1 * y1 + v2 * y2) := by positivity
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
      L * (v1 * y1 + v2 * y2) *
        ((g22 - g12) * v1 + (g11 - g12) * v2) := by
    exact mul_pos (mul_pos hL hw)
      (add_pos (mul_pos (sub_pos.mpr h12_22) hv1)
        (mul_pos (sub_pos.mpr h12_11) hv2))
  have hnonnegative : 0 ≤ τ * ((g22 - g12) + (g11 - g12)) := by
    exact mul_nonneg hτ
      (le_of_lt (add_pos (sub_pos.mpr h12_22) (sub_pos.mpr h12_11)))
  have hnegative :
      (g11 * g22 - g12 ^ 2) * (z1 + z2 - y1 - y2) < 0 := by
    apply mul_neg_of_pos_of_neg hdet
    linarith
  have hid :
      (g11 * g22 - g12 ^ 2) * (z1 + z2 - y1 - y2) =
        L * (v1 * y1 + v2 * y2) *
          ((g22 - g12) * v1 + (g11 - g12) * v2) +
        τ * ((g22 - g12) + (g11 - g12)) := by
    linear_combination (g22 - g12) * hrow1 + (g11 - g12) * hrow2
  linarith

/-- Scalar remainder behind the strict edge estimate.  The hypotheses are
weaker than the geometric ones: an upper bound on `d` is not required. -/
theorem edge_remainder_scalar (s b d : ℝ)
    (hs : 0 < s) (hb : 0 ≤ b) (hbs : b ≤ s) (hd : 0 ≤ d) :
    b ^ 2 / (2 * s) ≤ max d (s - Real.sqrt (s ^ 2 - b ^ 2 + d ^ 2)) := by
  let q : ℝ := b ^ 2 / (2 * s)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqid : 2 * s * q = b ^ 2 := by
    dsimp [q]
    field_simp [ne_of_gt hs]
  have hbsq : b ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbs) (add_nonneg hb (le_of_lt hs))]
  have hqs : q ≤ s := by
    apply (mul_le_mul_left (show 0 < 2 * s by positivity)).mp
    rw [hqid]
    nlinarith [sq_nonneg s]
  by_cases hdq : q ≤ d
  · exact hdq.trans (le_max_left _ _)
  · have hdq' : d ≤ q := le_of_lt (lt_of_not_ge hdq)
    have hdsq : d ^ 2 ≤ q ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hd hdq'
    have hroot : Real.sqrt (s ^ 2 - b ^ 2 + d ^ 2) ≤ s - q := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith
      · nlinarith
    exact (by linarith : q ≤ s - Real.sqrt (s ^ 2 - b ^ 2 + d ^ 2)).trans
      (le_max_right _ _)

theorem edge_remainder_scalar_pos (s b : ℝ) (hs : 0 < s) (hb : 0 < b) :
    0 < b ^ 2 / (2 * s) := by positivity

/-- A single norm comparison excludes singleton projection rows once the
radial first-variation equations are available. -/
theorem radial_singleton_impossible
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : ι → κ → ℝ) (h : ι → ℝ) (r : κ → ℝ) (c : ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (hh : ∀ i, 0 ≤ h i)
    (hr : ∀ j, 0 < r j) (hc : c < 1)
    (hradial : ∀ j, c * r j = ∑ i, Q i j * h i)
    (i : ι) (j : κ) (hQij : Q i j = 1) (hhr : h i = r j) : False := by
  classical
  have hterm : Q i j * h i ≤ ∑ k, Q k j * h k := by
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hQ k j) (hh k))
      (Finset.mem_univ i)
  rw [hQij, one_mul, hhr, ← hradial j] at hterm
  nlinarith [hr j]

/-- Every extra zero strictly decreases the radius.  This is the geometric
reason the support graph has no directed cycles. -/
theorem norm_lt_of_inner_sub_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hxy : x ≠ y) (hinner : 0 ≤ ⟪y, x - y⟫_ℝ) : ‖y‖ < ‖x‖ := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hid := norm_add_sq_real y (x - y)
  have hsum : y + (x - y) = x := by abel
  rw [hsum] at hid
  have hs : ‖y‖ ^ 2 < ‖x‖ ^ 2 := by nlinarith [sq_pos_of_pos hnorm]
  nlinarith [norm_nonneg x, norm_nonneg y]

section SupportGraph

variable {α : Type*}

/-- An acyclic graph with at most one arrow in each direction at a vertex
and no two disjoint arrows has an arrow whose complementary vertices have
no outgoing arrows.  No finiteness assumption or case enumeration is used.

For the transfer, the complementary vertices index full projection rows.
-/
theorem exists_arrow_with_full_complement
    (A : α → α → Prop) (ρ : α → ℝ)
    (hout : ∀ ⦃i j k⦄, A i j → A i k → j = k)
    (hin : ∀ ⦃i j k⦄, A i k → A j k → i = j)
    (hdecrease : ∀ ⦃i j⦄, A i j → ρ j < ρ i)
    (hintersect : ∀ ⦃i j k l⦄, A i j → A k l →
      i = k ∨ i = l ∨ j = k ∨ j = l)
    (hne : ∃ i j, A i j) :
    ∃ i j, A i j ∧ ∀ k, k ≠ i → k ≠ j → ∀ l, ¬ A k l := by
  classical
  obtain ⟨a, b, hab⟩ := hne
  have habne : a ≠ b := by
    intro h
    have := hdecrease hab
    simpa [h] using this
  by_cases hmore : ∃ c, c ≠ a ∧ c ≠ b ∧ ∃ d, A c d
  · obtain ⟨c, hca, hcb, d, hcd⟩ := hmore
    have hda : d = a := by
      rcases hintersect hab hcd with h | h | h | h
      · exact (hca h.symm).elim
      · exact h.symm
      · exact (hcb h.symm).elim
      · have hac : a = c := hin hab (by simpa only [← h] using hcd)
        exact (hca hac.symm).elim
    subst d
    refine ⟨c, a, hcd, ?_⟩
    intro k hkc hka l hkl
    have hkb : k = b := by
      rcases hintersect hab hkl with h | h | h | h
      · exact (hka h.symm).elim
      · have hck : c = k := hin hcd (by simpa only [← h] using hkl)
        exact (hkc hck.symm).elim
      · exact h.symm
      · have hak : a = k := hin hab (by simpa only [← h] using hkl)
        exact (hka hak.symm).elim
    subst k
    have hlc : l = c := by
      rcases hintersect hcd hkl with h | h | h | h
      · exact (hcb h).elim
      · exact h.symm
      · exact (habne h).elim
      · have hcb' : c = b := hin hcd (by simpa only [← h] using hkl)
        exact (hcb hcb').elim
    subst l
    have h₁ := hdecrease hab
    have h₂ := hdecrease hkl
    have h₃ := hdecrease hcd
    linarith
  · refine ⟨a, b, hab, ?_⟩
    intro k hka hkb l hkl
    exact hmore ⟨k, hka, hkb, l, hkl⟩

/-- Abstract last step of both support classifications.  The rule forbidding
an arrow with full complementary rows is supplied by the geometric Gram
obstruction, not postulated as part of a stationary configuration. -/
theorem no_arrows_of_complementary_rule
    (A : α → α → Prop) (ρ : α → ℝ)
    (hout : ∀ ⦃i j k⦄, A i j → A i k → j = k)
    (hin : ∀ ⦃i j k⦄, A i k → A j k → i = j)
    (hdecrease : ∀ ⦃i j⦄, A i j → ρ j < ρ i)
    (hintersect : ∀ ⦃i j k l⦄, A i j → A k l →
      i = k ∨ i = l ∨ j = k ∨ j = l)
    (hrule : ∀ i j, A i j →
      (∀ k, k ≠ i → k ≠ j → ∀ l, ¬ A k l) → False) :
    ∀ i j, ¬ A i j := by
  intro i j hij
  obtain ⟨a, b, hab, hfull⟩ :=
    exists_arrow_with_full_complement A ρ hout hin hdecrease hintersect ⟨i, j, hij⟩
  exact hrule a b hab hfull

end SupportGraph

end ShieldsKazarinoff
