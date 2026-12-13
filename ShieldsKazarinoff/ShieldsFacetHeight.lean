import ShieldsKazarinoff.HalfspaceBounds

/-!
# The height-spread lemma for the 2.03 refinement

Only square-root chords and rational arithmetic are used.  In particular,
there is no enumeration of polytope vertices and no optimization certificate.
The three larger heights lie between `L` and `U`, with mean `(L+U)/2`.
Two endpoint estimates for a concave square-root sum then force the least
normalized height below `1/75`.  Source-only, uncompiled draft.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace ShieldsKazarinoff.FacetRefinement

lemma sqrt_chord (a b x : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    x + Real.sqrt a * Real.sqrt b ≤
      (Real.sqrt a + Real.sqrt b) * Real.sqrt x := by
  have hx : 0 ≤ x := ha.trans hax
  have hb : 0 ≤ b := hx.trans hxb
  have h₁ : Real.sqrt a ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
  have h₂ : Real.sqrt x ≤ Real.sqrt b := Real.sqrt_le_sqrt hxb
  have h := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  nlinarith [Real.sq_sqrt hx]

lemma sqrt_mix (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt a + t * Real.sqrt b ≤ Real.sqrt ((1 - t) * a + t * b) := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hm : 0 ≤ (1 - t) * a + t * b := by positivity
  have hp : 0 ≤ t * (1 - t) * (Real.sqrt a - Real.sqrt b) ^ 2 := by positivity
  have hsq : ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 ≤
      (Real.sqrt ((1 - t) * a + t * b)) ^ 2 := by
    rw [Real.sq_sqrt hm]
    have hid : ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 +
        t * (1 - t) * (Real.sqrt a - Real.sqrt b) ^ 2 =
        (1 - t) * (Real.sqrt a) ^ 2 + t * (Real.sqrt b) ^ 2 := by ring
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hid
    linarith only [hid, hp]
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg ht' (Real.sqrt_nonneg a))
      (mul_nonneg ht (Real.sqrt_nonneg b)))
    (Real.sqrt_nonneg ((1 - t) * a + t * b))).mp hsq

private lemma endpoint_root_lower :
    (73323 / 40000 : ℝ) < Real.sqrt (1 / 75) +
      (3 / 2) * (Real.sqrt (131 / 450) + Real.sqrt (11 / 30)) := by
  have h₀ : (11547 / 100000 : ℝ) < Real.sqrt (1 / 75) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 75), Real.sqrt_nonneg (1 / 75 : ℝ)]
  have h₁ : (53954 / 100000 : ℝ) < Real.sqrt (131 / 450) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 131 / 450), Real.sqrt_nonneg (131 / 450 : ℝ)]
  have h₂ : (60553 / 100000 : ℝ) < Real.sqrt (11 / 30) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 30), Real.sqrt_nonneg (11 / 30 : ℝ)]
  linarith

private lemma second_endpoint_root_lower :
    (73323 / 40000 : ℝ) < Real.sqrt (3 / 25) +
      (3 / 2) * (Real.sqrt (17 / 150) + Real.sqrt (71 / 150)) := by
  have h₀ : (1 / 3 : ℝ) < Real.sqrt (3 / 25) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 25), Real.sqrt_nonneg (3 / 25 : ℝ)]
  have h₁ : (1 / 3 : ℝ) < Real.sqrt (17 / 150) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17 / 150), Real.sqrt_nonneg (17 / 150 : ℝ)]
  have h₂ : (2 / 3 : ℝ) < Real.sqrt (71 / 150) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 71 / 150), Real.sqrt_nonneg (71 / 150 : ℝ)]
  linarith

/-- The narrow first interval is handled by concavity at two rational
endpoints.  Every numerical comparison is reduced to an exact square. -/
private lemma concave_root_lower (m : ℝ) (hm : 1 / 75 ≤ m) (hm' : m ≤ 3 / 25) :
    (73323 / 40000 : ℝ) < Real.sqrt m +
      (3 / 2) * (Real.sqrt ((47 / 50 - 5 * m) / 3) +
        Real.sqrt ((53 / 50 + 3 * m) / 3)) := by
  let t : ℝ := (75 * m - 1) / 8
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hm_eq : (1 - t) * (1 / 75) + t * (3 / 25) = m := by dsimp [t]; ring
  have hL_eq : (1 - t) * (131 / 450) + t * (17 / 150) = (47 / 50 - 5 * m) / 3 := by
    dsimp [t]; ring
  have hU_eq : (1 - t) * (11 / 30) + t * (71 / 150) = (53 / 50 + 3 * m) / 3 := by
    dsimp [t]; ring
  have h₀ := sqrt_mix (1 / 75) (3 / 25) t (by norm_num) (by norm_num) ht ht1
  have h₁ := sqrt_mix (131 / 450) (17 / 150) t (by norm_num) (by norm_num) ht ht1
  have h₂ := sqrt_mix (11 / 30) (71 / 150) t (by norm_num) (by norm_num) ht ht1
  rw [hm_eq] at h₀
  rw [hL_eq] at h₁
  rw [hU_eq] at h₂
  have hA := endpoint_root_lower
  have hB := second_endpoint_root_lower
  have hmix : (73323 / 40000 : ℝ) <
      (1 - t) * (Real.sqrt (1 / 75) + (3 / 2) *
        (Real.sqrt (131 / 450) + Real.sqrt (11 / 30))) +
      t * (Real.sqrt (3 / 25) + (3 / 2) *
        (Real.sqrt (17 / 150) + Real.sqrt (71 / 150))) := by
    by_cases ht0 : t = 0
    · simpa [ht0] using hA
    · have h₃ := mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr ht1)
      have h₄ := mul_lt_mul_of_pos_left hB (lt_of_le_of_ne ht (Ne.symm ht0))
      nlinarith only [h₃, h₄]
  linarith

theorem minimum_height_lt (m b c d : ℝ)
    (hm : 0 ≤ m) (hmb : m ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hs : m + b + c + d = 1) (hspread : d - b ≤ 3 / 100 + 2 * m)
    (hroot : (Real.sqrt m + Real.sqrt b + Real.sqrt c + Real.sqrt d) ^ 2 ≤ 84 / 25) :
    m < 1 / 75 := by
  by_contra hsmall
  have hma : 1 / 75 ≤ m := le_of_not_gt hsmall
  have hb : 0 ≤ b := hm.trans hmb
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  let T := Real.sqrt m + Real.sqrt b + Real.sqrt c + Real.sqrt d
  have hT : 0 ≤ T := by dsimp [T]; positivity
  by_cases hlow : m ≤ 3 / 25
  · let L : ℝ := (47 / 50 - 5 * m) / 3
    let U : ℝ := (53 / 50 + 3 * m) / 3
    have hL : 0 < L := by dsimp [L]; linarith
    have hU : 0 < U := by dsimp [U]; linarith
    have hLb : L ≤ b := by dsimp [L]; linarith
    have hdU : d ≤ U := by dsimp [U]; linarith
    have hLc : L ≤ c := hLb.trans hbc
    have hLd : L ≤ d := hLc.trans hcd
    have hbU : b ≤ U := hbc.trans (hcd.trans hdU)
    have hcU : c ≤ U := hcd.trans hdU
    have hbch := sqrt_chord L U b hL.le hLb hbU
    have hcch := sqrt_chord L U c hL.le hLc hcU
    have hdch := sqrt_chord L U d hL.le hLd hdU
    have hsum : b + c + d = (3 / 2) * (L + U) := by dsimp [L, U]; linarith
    have hden : 0 < Real.sqrt L + Real.sqrt U := add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hU)
    have hcore : (3 / 2) * (Real.sqrt L + Real.sqrt U) ≤
        Real.sqrt b + Real.sqrt c + Real.sqrt d := by
      apply (mul_le_mul_left hden).mp
      nlinarith [Real.sq_sqrt hL.le, Real.sq_sqrt hU.le]
    have hconc := concave_root_lower m hma hlow
    change (73323 / 40000 : ℝ) < Real.sqrt m + (3 / 2) * (Real.sqrt L + Real.sqrt U) at hconc
    have hlarge : (73323 / 40000 : ℝ) < T := by dsimp [T]; linarith
    change T ^ 2 ≤ 84 / 25 at hroot
    nlinarith
  · have hma' : 3 / 25 ≤ m := le_of_lt (lt_of_not_ge hlow)
    have hmd : m ≤ d := hmb.trans (hbc.trans hcd)
    have hupper : d ≤ 16 / 25 := by linarith
    have ha : (0 : ℝ) ≤ 3 / 25 := by norm_num
    have hmch := sqrt_chord (3 / 25) (16 / 25) m ha hma' (hmd.trans hupper)
    have hbch := sqrt_chord (3 / 25) (16 / 25) b ha (hma'.trans hmb) (hbc.trans (hcd.trans hupper))
    have hcch := sqrt_chord (3 / 25) (16 / 25) c ha (hma'.trans (hmb.trans hbc)) (hcd.trans hupper)
    have hdch := sqrt_chord (3 / 25) (16 / 25) d ha (hma'.trans hmd) hupper
    have hsqrt : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 16 / 25), Real.sqrt_nonneg (16 / 25 : ℝ)]
    have hsqrt' : (1732 / 5000 : ℝ) < Real.sqrt (3 / 25) := by
      nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg (3 / 25 : ℝ)]
    have hden : 0 < Real.sqrt (3 / 25 : ℝ) + 4 / 5 := by positivity
    have hbound : 3 * Real.sqrt (3 / 25 : ℝ) + 4 / 5 ≤ T := by
      apply (mul_le_mul_left hden).mp
      rw [hsqrt] at hmch hbch hcch hdch
      dsimp [T]
      nlinarith [Real.sq_sqrt ha]
    have hlarge : (73323 / 40000 : ℝ) < T := by linarith
    change T ^ 2 ≤ 84 / 25 at hroot
    nlinarith

end ShieldsKazarinoff.FacetRefinement
