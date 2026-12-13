import ShieldsKazarinoff.DeficitLower
import ShieldsKazarinoff.DeficitOneUpper

/-!
# Two-upper maxima without coefficient-dominance sorting

The free coefficient normalized by the geometric mean of the other two is t.
The first variation gives t²-2t+√2/2>0, while λ>1 gives t+1/t<71/28.
Together these force 3/2<t<21/10. This replaces the longer largest/middle/
smallest coefficient discussion in the analytic manuscript.
Uncompiled draft with explicit proof scripts.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.DeficitTwoUpper

lemma ratio_forces_lower (t : ℝ) (ht : 0 < t)
    (hratio : t + 1 / t < (71 : ℝ) / 28) : (12 : ℝ) / 25 < t := by
  by_contra hbad
  have hsmall : t ≤ (12 : ℝ) / 25 := le_of_not_gt hbad
  have hm := mul_lt_mul_of_pos_right hratio ht
  have hid : (t + 1 / t) * t = t ^ 2 + 1 := by
    field_simp [ne_of_gt ht]
    ring
  rw [hid] at hm
  have hp := mul_nonneg_of_nonpos_of_nonpos
    (show t - 12 / 25 ≤ 0 by linarith)
    (show t + 12 / 25 - 71 / 28 ≤ 0 by linarith)
  nlinarith

lemma normalized_range (t : ℝ) (ht : 0 < t)
    (hratio : t + 1 / t < (71 : ℝ) / 28)
    (hpoly : 0 < t ^ 2 - 2 * t + Real.sqrt 2 / 2) :
    (3 : ℝ) / 2 < t ∧ t < (21 : ℝ) / 10 := by
  have hlo := ratio_forces_lower t ht hratio
  have ht3 : (3 : ℝ) / 2 < t := by
    by_contra hbad
    have hhi : t ≤ (3 : ℝ) / 2 := le_of_not_gt hbad
    have hp := mul_nonneg (show 0 ≤ t - 12 / 25 by linarith)
      (show 0 ≤ 3 / 2 - t by linarith)
    nlinarith [sqrt_two_lt_99_70]
  refine ⟨ht3, ?_⟩
  by_contra hbad
  have hhi : (21 : ℝ) / 10 ≤ t := le_of_not_gt hbad
  have hmono := DeficitSymmetry.ratio_monotone t (21 / 10) (by linarith)
    (by norm_num) hhi
  norm_num at hmono
  linarith

lemma lambda_ratio_bound (p : DeficitLower.Parameters) (hλ : 1 < p.lam) :
    p.t + 1 / p.t < (71 : ℝ) / 28 := by
  have hl := p.lam_le
  have hsym : p.t + 1 / p.t < (5 * Real.sqrt 2 - 2) / 2 := by
    apply (mul_lt_mul_right sqrt_two_pos).mp
    dsimp [DeficitLower.lambda₀] at hl
    nlinarith [sqrt_two_sq]
  linarith [sqrt_two_lt_99_70]

lemma capacity_controls_free (p : DeficitLower.Parameters) (X : ℝ)
    (hX : 0 < X)
    (hcap : 2 * p.t * X ≤ kappa * (p.t - 2 * p.q) + 2 / p.t) :
    0 < p.t ^ 2 - 2 * p.t + Real.sqrt 2 / 2 ∧
      X ≤ DeficitCritical.twoUpperHeight p.t := by
  have ht := p.t_pos
  have hq := p.q_ge_one
  have hk := kappa_pos
  have hcompare : kappa * (p.t - 2 * p.q) + 2 / p.t ≤
      kappa * (p.t - 2) + 2 / p.t := by
    have hmul := mul_nonneg hk.le (sub_nonneg.mpr hq)
    nlinarith
  have hpositive : 0 < kappa * (p.t - 2) + 2 / p.t :=
    (mul_pos (by positivity : 0 < 2 * p.t) hX).trans_le (hcap.trans hcompare)
  have hid : p.t * (kappa * (p.t - 2) + 2 / p.t) =
      kappa * (p.t ^ 2 - 2 * p.t + Real.sqrt 2 / 2) := by
    field_simp [ne_of_gt ht]
    dsimp [kappa]
    ring_nf
    simp only [sqrt_two_sq]
    ring
  have hprod := mul_pos ht hpositive
  rw [hid] at hprod
  have hpoly := (mul_pos_iff_of_pos_left hk).mp hprod
  have hheight : 2 * p.t * DeficitCritical.twoUpperHeight p.t =
      kappa * (p.t - 2) + 2 / p.t := by
    dsimp [DeficitCritical.twoUpperHeight, kappa]
    field_simp [ne_of_gt ht]
    ring
  refine ⟨hpoly, ?_⟩
  have h := hcap.trans hcompare
  rw [← hheight] at h
  exact (mul_le_mul_left (by positivity : 0 < 2 * p.t)).mp h

lemma ordered_maximum_lt_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x)
    (hmax : ∀ y, InDeficitBox d.beta y → boxValue d.beta y ≤ boxValue d.beta x)
    (hλ : 1 < boxLambda d.beta) (hxpos : ∀ i, 0 < x i)
    (hfree : x 0 < triCap d.beta 0)
    (hupper1 : x 1 = triCap d.beta 1) (hupper2 : x 2 = triCap d.beta 2) :
    boxValue d.beta x < 1 := by
  obtain ⟨p, ht, hq, hw, hcap0, hcap1, hcap2, hgram, hlam, hD⟩ :=
    DeficitLower.normalized_parameters d ha
  let m := Real.sqrt (d.beta 1 * d.beta 2)
  have hm : 0 < m := Real.sqrt_pos.mpr (mul_pos (d.beta_pos 1) (d.beta_pos 2))
  have hg0 := boxGradient_eq_zero_of_free d.beta x hx hmax 0 (hxpos 0) hfree
  have hg1 := boxGradient_nonneg_of_pos d.beta x hx hmax 1 (hxpos 1)
  have hg2 := boxGradient_nonneg_of_pos d.beta x hx hmax 2 (hxpos 2)
  have hsum : 0 ≤ ∑ j, d.beta j * boxGradient d.beta x j := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hg0, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg (d.beta_pos 1).le hg1) (mul_nonneg (d.beta_pos 2).le hg2)
  rw [DeficitOneUpper.weighted_gradient] at hsum
  have hcapacity : 0 ≤ (∑ j, d.beta j * triCap d.beta j) -
      2 * ∑ j, d.beta j * x j := by
    by_contra hbad
    have hneg := mul_neg_of_pos_of_neg (show 0 < boxLambda d.beta by linarith)
      (lt_of_not_ge hbad)
    linarith
  have hraw : 2 * d.beta 0 * x 0 ≤ d.beta 0 * triCap d.beta 0 -
      d.beta 1 * triCap d.beta 1 - d.beta 2 * triCap d.beta 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hupper1, hupper2] at hcapacity
    linarith
  have hnorm : 2 * p.t * x 0 ≤ kappa * (p.t - 2 * p.q) + 2 / p.t := by
    have hd := div_le_div_of_nonneg_right hraw hm.le
    rw [hD] at hd
    have hleft : (2 * d.beta 0 * x 0) / m = 2 * p.t * x 0 := by
      rw [ht]
      dsimp [m]
      ring
    simpa only [hleft] using hd
  obtain ⟨hpoly, hheight⟩ := capacity_controls_free p (x 0) (hxpos 0) hnorm
  have hpλ : 1 < p.lam := by rwa [← hlam]
  obtain ⟨htlow, hthigh⟩ := normalized_range p.t p.t_pos (lambda_ratio_bound p hpλ) hpoly
  let E := ‖triCap d.beta 1 • d.v 1 + triCap d.beta 2 • d.v 2‖ ^ 2
  have hE : E ≤ DeficitCritical.pairEnvelope p.t := by
    have hpair := DeficitPair.pair_vertex_comparison p.t p.q p.w (by linarith)
      p.t_lt p.q_ge_one p.q_lt p.relation
    have hid : E = DeficitPair.energy p.t p.q p.w := by
      dsimp [E]
      rw [norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, d.v_norm, mul_one, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_smul_right, d.inner_eq_triGram,
        hgram, hcap1, hcap2]
      dsimp [DeficitPair.energy, DeficitLower.Parameters.a, DeficitLower.Parameters.b,
        DeficitLower.Parameters.c, DeficitLower.Parameters.d, DeficitLower.Parameters.e]
      ring
    rw [hid]
    exact hpair
  let z := boxLambda d.beta - 1
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hzupper : z ≤ 5 - 3 * Real.sqrt 2 := by
    have h := p.lam_le_L
    rw [← hlam] at h
    dsimp [DeficitLower.L] at h
    dsimp [z]
    linarith
  have hdiag (j : Fin 3) : triGram d.beta j j = 1 := by simp [triGram]
  have h10 := DeficitInterior.gram_symm d.beta 1 0
  have h20 := DeficitInterior.gram_symm d.beta 2 0
  have h21 := DeficitInterior.gram_symm d.beta 2 1
  have hEexpand : E = triCap d.beta 1 ^ 2 + triCap d.beta 2 ^ 2 +
      2 * triCap d.beta 1 * triCap d.beta 2 * triGram d.beta 1 2 := by
    dsimp [E]
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, d.v_norm, mul_one, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, d.inner_eq_triGram]
    ring
  have hvalue : boxValue d.beta x = E + z * (x 0) ^ 2 := by
    have hid : boxValue d.beta x - (E + z * (x 0) ^ 2) = x 0 * boxGradient d.beta x 0 := by
      rw [hEexpand]
      dsimp [boxValue, boxGradient, z]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hupper1, hupper2, hdiag, h10, h20, h21]
      ring
    rw [hg0, mul_zero] at hid
    linarith
  rw [hvalue]
  exact DeficitCritical.two_upper_normalized_bound p.t (x 0) z E htlow hthigh
    (hx 0).1 hheight hz hzupper hE

theorem two_upper_lt_one (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hx : InDeficitBox d.beta x)
    (hmax : ∀ y, InDeficitBox d.beta y → boxValue d.beta y ≤ boxValue d.beta x)
    (hλ : 1 < boxLambda d.beta) (hxpos : ∀ i, 0 < x i)
    (i : Fin 3) (hi : x i < triCap d.beta i)
    (hupper : ∀ j, j ≠ i → x j = triCap d.beta j) : boxValue d.beta x < 1 := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have he0 : e 0 = i := Equiv.swap_apply_left _ _
  let d' := d.reindex e
  let x' := x ∘ e
  have ha' : ∀ j, 0 < triCap d'.beta j := by
    intro j
    change 0 < triCap (d.beta ∘ e) j
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos]
    exact ha _
  have hx' : InDeficitBox d'.beta x' :=
    (DeficitSymmetry.box_perm d.beta x d.beta_pos e).mpr hx
  have hmax' : ∀ y, InDeficitBox d'.beta y → boxValue d'.beta y ≤ boxValue d'.beta x' := by
    intro y hy
    let y' := y ∘ e.symm
    have hy' : InDeficitBox d.beta y' := by
      intro j
      have h := hy (e.symm j)
      change 0 ≤ y (e.symm j) ∧ y (e.symm j) ≤ triCap (d.beta ∘ e) (e.symm j) at h
      simpa [y', DeficitSymmetry.cap_perm d.beta d.beta_pos e] using h
    have hm := hmax y' hy'
    have hey : y' ∘ e = y := by funext j; simp [y', Function.comp_def]
    change boxValue (d.beta ∘ e) y ≤ boxValue (d.beta ∘ e) (x ∘ e)
    rw [← hey, DeficitSymmetry.value_perm d.beta y' d.beta_pos,
      DeficitSymmetry.value_perm d.beta x d.beta_pos]
    exact hm
  have hλ' : 1 < boxLambda d'.beta := by
    change 1 < boxLambda (d.beta ∘ e)
    rw [DeficitSymmetry.lambda_perm d.beta d.beta_pos]
    exact hλ
  have hpos' : ∀ j, 0 < x' j := fun j => hxpos (e j)
  have hi' : x' 0 < triCap d'.beta 0 := by
    change x (e 0) < triCap (d.beta ∘ e) 0
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos, he0]
    exact hi
  have hupper' : ∀ j, j ≠ (0 : Fin 3) → x' j = triCap d'.beta j := by
    intro j hj
    change x (e j) = triCap (d.beta ∘ e) j
    rw [DeficitSymmetry.cap_perm d.beta d.beta_pos]
    apply hupper
    intro heq
    exact hj (e.injective (heq.trans he0.symm))
  have h := ordered_maximum_lt_one d' ha' x' hx' hmax' hλ' hpos' hi'
    (hupper' 1 (by decide)) (hupper' 2 (by decide))
  change boxValue (d.beta ∘ e) (x ∘ e) < 1 at h
  rwa [DeficitSymmetry.value_perm d.beta x d.beta_pos] at h

end ShieldsKazarinoff.DeficitTwoUpper
