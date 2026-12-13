import ShieldsKazarinoff.ShieldsFacetHeight

/-!
# Four scalar cut classes for the universal `9/4` bound

Uncompiled source draft. The input contains only nonnegative balancing
weights and the actual opposite-pair norm bounds. No cut inequality or
optimization conclusion is stored in the input.

The two square-root concentration arguments can be replaced by single
chords. Their remaining scalar comparisons factor as
`(1/2-t)*(t+2-3*q)` and `(T-t)*(t+4*T-3)`, respectively.
The small-denominator cases also have explicit polynomial factorizations.
-/

noncomputable section
open scoped BigOperators

namespace ShieldsKazarinoff.NineQuarters

structure CutData where
  a b c d x y z : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  hsum : a + b + c + d = 1
  ha_half : a ≤ 1 / 2
  hb_half : b ≤ 1 / 2
  hc_half : c ≤ 1 / 2
  hd_half : d ≤ 1 / 2
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hden : x + y + z ≤ 1
  hx_ab : x ≤ a + b
  hx_cd : x ≤ c + d
  hy_ac : y ≤ a + c
  hy_bd : y ≤ b + d
  hz_ad : z ≤ a + d
  hz_bc : z ≤ b + c

/-- Exchange the two pairs `ab | cd`; the three denominator labels stay fixed. -/
def CutData.pairSwap (D : CutData) : CutData where
  a := D.c
  b := D.d
  c := D.a
  d := D.b
  x := D.x
  y := D.y
  z := D.z
  ha := D.hc
  hb := D.hd
  hc := D.ha
  hd := D.hb
  hsum := by linarith [D.hsum]
  ha_half := D.hc_half
  hb_half := D.hd_half
  hc_half := D.ha_half
  hd_half := D.hb_half
  hx := D.hx
  hy := D.hy
  hz := D.hz
  hden := D.hden
  hx_ab := D.hx_cd
  hx_cd := D.hx_ab
  hy_ac := by simpa only [add_comm] using D.hy_ac
  hy_bd := by simpa only [add_comm] using D.hy_bd
  hz_ad := by simpa only [add_comm] using D.hz_bc
  hz_bc := by simpa only [add_comm] using D.hz_ad

/-- Reverse the four weights; opposite-pair denominator labels stay fixed. -/
def CutData.reverse (D : CutData) : CutData where
  a := D.d
  b := D.c
  c := D.b
  d := D.a
  x := D.x
  y := D.y
  z := D.z
  ha := D.hd
  hb := D.hc
  hc := D.hb
  hd := D.ha
  hsum := by linarith [D.hsum]
  ha_half := D.hd_half
  hb_half := D.hc_half
  hc_half := D.hb_half
  hd_half := D.ha_half
  hx := D.hx
  hy := D.hy
  hz := D.hz
  hden := D.hden
  hx_ab := by simpa only [add_comm] using D.hx_cd
  hx_cd := by simpa only [add_comm] using D.hx_ab
  hy_ac := by simpa only [add_comm] using D.hy_bd
  hy_bd := by simpa only [add_comm] using D.hy_ac
  hz_ad := by simpa only [add_comm] using D.hz_ad
  hz_bc := by simpa only [add_comm] using D.hz_bc

private lemma cauchy_two (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y := by
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < (![x, y] : Fin 2 → ℝ) i := by
    intro i _
    fin_cases i
    · simpa using hx
    · simpa using hy
  simpa [Fin.sum_univ_two] using
    (Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin 2))
      (![a, b] : Fin 2 → ℝ) (g := ![x, y]) hp)

private lemma cauchy_three (a b c x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z := by
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      0 < (![x, y, z] : Fin 3 → ℝ) i := by
    intro i _
    fin_cases i
    · simpa using hx
    · simpa using hy
    · simpa using hz
  simpa [Fin.sum_univ_three, add_assoc] using
    (Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin 3))
      (![a, b, c] : Fin 3 → ℝ) (g := ![x, y, z]) hp)

private lemma weighted_three (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z ≤ 1) :
    (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 ≤ a / x + b / y + c / z := by
  have h := cauchy_three (Real.sqrt a) (Real.sqrt b) (Real.sqrt c) x y z hx hy hz
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc] at h
  have hd : 0 < x + y + z := by positivity
  have hstep : (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 ≤
      (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 / (x + y + z) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs
      (sq_nonneg (Real.sqrt a + Real.sqrt b + Real.sqrt c))]
  exact hstep.trans h

/-- The full-set cut. -/
theorem full_cut (D : CutData) : 9 ≤ 1 / D.x + 1 / D.y + 1 / D.z := by
  have h := weighted_three 1 1 1 D.x D.y D.z
    (by norm_num) (by norm_num) (by norm_num) D.hx D.hy D.hz D.hden
  norm_num at h ⊢
  exact h

private lemma singleton_root_sum (a b c d : ℝ)
    (ha : 1 / 16 ≤ a) (ha' : a ≤ 1 / 4)
    (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d)
    (hb : b ≤ 1 / 2) (hc : c ≤ 1 / 2) (hd : d ≤ 1 / 2)
    (hs : 1 - a ≤ b + c + d) :
    3 / 2 ≤ Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  let t := Real.sqrt a
  let q := Real.sqrt (1 / 2 : ℝ)
  have ha0 : 0 ≤ a := by linarith
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have htsq : t ^ 2 = a := Real.sq_sqrt ha0
  have hqsq : q ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have htlow : 1 / 4 ≤ t := by nlinarith
  have htup : t ≤ 1 / 2 := by nlinarith
  have hqup : q ≤ 3 / 4 := by nlinarith
  have hp : 0 ≤ (1 / 2 - t) * (t + 2 - 3 * q) :=
    mul_nonneg (by linarith) (by linarith)
  have hbase : (3 / 2) * (t + q) ≤ 1 - a + 3 * t * q := by
    nlinarith only [hp, htsq]
  have h₁ := FacetRefinement.sqrt_chord a (1 / 2) b ha0 hab hb
  have h₂ := FacetRefinement.sqrt_chord a (1 / 2) c ha0 hac hc
  have h₃ := FacetRefinement.sqrt_chord a (1 / 2) d ha0 had hd
  change b + t * q ≤ (t + q) * Real.sqrt b at h₁
  change c + t * q ≤ (t + q) * Real.sqrt c at h₂
  change d + t * q ≤ (t + q) * Real.sqrt d at h₃
  have hden : 0 < t + q := by linarith
  apply (mul_le_mul_left hden).mp
  nlinarith only [hbase, hs, h₁, h₂, h₃]

private lemma triple_root_sum (a b c d : ℝ)
    (ha : 1 / 4 ≤ a) (ha' : a ≤ 1 / 2)
    (hab : 1 - a ≤ b) (hac : 1 - a ≤ c) (had : 1 - a ≤ d)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hs : 2 + a ≤ b + c + d) :
    3 * Real.sqrt (3 / 4 : ℝ) ≤ Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  let t := Real.sqrt (1 - a)
  let T := Real.sqrt (3 / 4 : ℝ)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have htsq : t ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hTsq : T ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have htT : t ≤ T := Real.sqrt_le_sqrt (by linarith)
  have hTlow : 3 / 4 ≤ T := by nlinarith
  have hp : 0 ≤ (T - t) * (t + 4 * T - 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hbase : 3 * T * (t + 1) ≤ 2 + a + 3 * t := by
    nlinarith only [hp, htsq, hTsq]
  have h₁ : b + t ≤ (t + 1) * Real.sqrt b := by
    simpa [t] using FacetRefinement.sqrt_chord (1 - a) 1 b (by linarith) hab hb
  have h₂ : c + t ≤ (t + 1) * Real.sqrt c := by
    simpa [t] using FacetRefinement.sqrt_chord (1 - a) 1 c (by linarith) hac hc
  have h₃ : d + t ≤ (t + 1) * Real.sqrt d := by
    simpa [t] using FacetRefinement.sqrt_chord (1 - a) 1 d (by linarith) had hd
  change 3 * T ≤ _
  apply (mul_le_mul_left (show 0 < t + 1 by linarith)).mp
  nlinarith only [hbase, hs, h₁, h₂, h₃]

private lemma sqrt_linear_lower (r : ℝ) (hr : 1 / 16 ≤ r) (hr' : r ≤ 1 / 2) :
    r + 3 / 16 ≤ Real.sqrt r := by
  have hnonneg : 0 ≤ r := by linarith
  have hp : 0 ≤ (r - 1 / 16) * (9 / 16 - r) :=
    mul_nonneg (by linarith) (by linarith)
  apply (sq_le_sq₀ (by linarith : 0 ≤ r + 3 / 16) (Real.sqrt_nonneg r)).mp
  rw [Real.sq_sqrt hnonneg]
  nlinarith only [hp]

private lemma small_singleton_fraction (t x : ℝ)
    (hx : 0 < x) (hxt : x ≤ t) (ht : t ≤ 1 / 8) :
    9 / 4 ≤ t / (2 * x) + 2 * (1 - t) ^ 2 / (1 - x) := by
  have ht0 : 0 ≤ t := by linarith
  have hx1 : 0 < 1 - x := by linarith
  have hp : 0 ≤ (t - x) * (1 - 5 * x + 4 * t * x) := by
    apply mul_nonneg (by linarith)
    have htx : 0 ≤ t * x := mul_nonneg ht0 hx.le
    nlinarith
  have hid :
      (t / (2 * x) + 2 * (1 - t) ^ 2 / (1 - x) - (1 / 2 + 2 * (1 - t))) *
          (2 * x * (1 - x)) = (t - x) * (1 - 5 * x + 4 * t * x) := by
    field_simp [ne_of_gt hx, ne_of_gt hx1]
    <;> ring
  have hprod : 0 ≤
      (t / (2 * x) + 2 * (1 - t) ^ 2 / (1 - x) - (1 / 2 + 2 * (1 - t))) *
          (2 * x * (1 - x)) := by rw [hid]; exact hp
  have hstep := nonneg_of_mul_nonneg_left hprod
    (show 0 < 2 * x * (1 - x) by positivity)
  linarith

private lemma two_small_coefficients (r s y z : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r ≤ 1 / 2) (hs' : s ≤ 1 / 2)
    (hy : 0 < y) (hz : 0 < z) :
    2 * (r + s) ^ 2 / (y + z) ≤ r / y + s / z := by
  have hr2 : r ^ 2 ≤ r / 2 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]
  have hs2 : s ^ 2 ≤ s / 2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have h := cauchy_two r s y z hy hz
  have h₁ := div_le_div_of_nonneg_right hr2 hy.le
  have h₂ := div_le_div_of_nonneg_right hs2 hz.le
  have heq₁ : (r / 2) / y = (r / y) / 2 := by ring
  have heq₂ : (s / 2) / z = (s / z) / 2 := by ring
  rw [heq₁] at h₁
  rw [heq₂] at h₂
  have heq : 2 * (r + s) ^ 2 / (y + z) = 2 * ((r + s) ^ 2 / (y + z)) := by ring
  rw [heq]
  linarith

private lemma singleton_small_pair (a b c d x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hc' : c ≤ 1 / 2) (hd' : d ≤ 1 / 2) (hs : a + b + c + d = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hden : x + y + z ≤ 1) (hxab : x ≤ a + b) (hab : a + b ≤ 1 / 8) :
    9 / 4 ≤ max a b / x + max a c / y + max a d / z := by
  let t := a + b
  have ht : t ≤ 1 / 8 := hab
  have hxt : x ≤ t := hxab
  have hfirst : t / (2 * x) ≤ max a b / x := by
    have hm : t / 2 ≤ max a b := by
      dsimp [t]
      linarith [le_max_left a b, le_max_right a b]
    have h := div_le_div_of_nonneg_right hm hx.le
    convert h using 1 <;> ring
  have hx1 : 0 < 1 - x := by linarith
  have hcauchy := two_small_coefficients c d y z hc hd hc' hd' hy hz
  have hcd : c + d = 1 - t := by dsimp [t]; linarith
  rw [hcd] at hcauchy
  have hdenmove : 2 * (1 - t) ^ 2 / (1 - x) ≤ 2 * (1 - t) ^ 2 / (y + z) :=
    div_le_div_of_nonneg_left (by positivity) (add_pos hy hz) (by linarith)
  have hsecond : 2 * (1 - t) ^ 2 / (1 - x) ≤ max a c / y + max a d / z := by
    calc
      _ ≤ c / y + d / z := hdenmove.trans hcauchy
      _ ≤ _ := add_le_add
        (div_le_div_of_nonneg_right (le_max_right a c) hy.le)
        (div_le_div_of_nonneg_right (le_max_right a d) hz.le)
  have hsmall := small_singleton_fraction t x hx hxt ht
  linarith

/-- The singleton cut, including all zero-weight cases. -/
theorem singleton_cut (D : CutData) :
    9 / 4 ≤ max D.a D.b / D.x + max D.a D.c / D.y + max D.a D.d / D.z := by
  by_cases hlarge : 1 / 4 ≤ D.a
  · have h₁ := div_le_div_of_nonneg_right
      (hlarge.trans (le_max_left D.a D.b)) D.hx.le
    have h₂ := div_le_div_of_nonneg_right
      (hlarge.trans (le_max_left D.a D.c)) D.hy.le
    have h₃ := div_le_div_of_nonneg_right
      (hlarge.trans (le_max_left D.a D.d)) D.hz.le
    have hfull := full_cut D
    have hq : (1 / 4 : ℝ) / D.x + (1 / 4) / D.y + (1 / 4) / D.z =
        (1 / D.x + 1 / D.y + 1 / D.z) / 4 := by ring
    nlinarith only [h₁, h₂, h₃, hfull, hq]
  have haquarter : D.a ≤ 1 / 4 := le_of_not_ge hlarge
  by_cases hmiddle : 1 / 16 ≤ D.a
  · have hroot := singleton_root_sum D.a (max D.a D.b) (max D.a D.c) (max D.a D.d)
      hmiddle haquarter (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (max_le D.ha_half D.hb_half) (max_le D.ha_half D.hc_half)
      (max_le D.ha_half D.hd_half)
      (by linarith [D.hsum, le_max_right D.a D.b, le_max_right D.a D.c,
        le_max_right D.a D.d])
    have hcs := weighted_three (max D.a D.b) (max D.a D.c) (max D.a D.d)
      D.x D.y D.z (D.ha.trans (le_max_left _ _))
      (D.ha.trans (le_max_left _ _)) (D.ha.trans (le_max_left _ _))
      D.hx D.hy D.hz D.hden
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by positivity : 0 ≤ Real.sqrt (max D.a D.b) + Real.sqrt (max D.a D.c) +
        Real.sqrt (max D.a D.d))).mpr hroot
    nlinarith only [hcs, hsq]
  have hasmall : D.a ≤ 1 / 16 := le_of_not_ge hmiddle
  by_cases hab : D.a + D.b ≤ 1 / 8
  · exact singleton_small_pair D.a D.b D.c D.d D.x D.y D.z
      D.ha D.hb D.hc D.hd D.hc_half D.hd_half D.hsum
      D.hx D.hy D.hz D.hden D.hx_ab hab
  by_cases hac : D.a + D.c ≤ 1 / 8
  · have h := singleton_small_pair D.a D.c D.b D.d D.y D.x D.z
      D.ha D.hc D.hb D.hd D.hb_half D.hd_half (by linarith [D.hsum])
      D.hy D.hx D.hz (by linarith [D.hden]) D.hy_ac hac
    linarith
  by_cases had : D.a + D.d ≤ 1 / 8
  · have h := singleton_small_pair D.a D.d D.b D.c D.z D.x D.y
      D.ha D.hd D.hb D.hc D.hb_half D.hc_half (by linarith [D.hsum])
      D.hz D.hx D.hy (by linarith [D.hden]) D.hz_ad had
    linarith
  have hb : 1 / 16 ≤ D.b := by linarith
  have hc : 1 / 16 ≤ D.c := by linarith
  have hd : 1 / 16 ≤ D.d := by linarith
  have hroot : 3 / 2 ≤
      Real.sqrt (max D.a D.b) + Real.sqrt (max D.a D.c) + Real.sqrt (max D.a D.d) := by
    have h₁ := sqrt_linear_lower D.b hb D.hb_half
    have h₂ := sqrt_linear_lower D.c hc D.hc_half
    have h₃ := sqrt_linear_lower D.d hd D.hd_half
    linarith [D.hsum, Real.sqrt_le_sqrt (le_max_right D.a D.b),
      Real.sqrt_le_sqrt (le_max_right D.a D.c), Real.sqrt_le_sqrt (le_max_right D.a D.d)]
  have hcs := weighted_three (max D.a D.b) (max D.a D.c) (max D.a D.d)
    D.x D.y D.z (D.ha.trans (le_max_left _ _))
    (D.ha.trans (le_max_left _ _)) (D.ha.trans (le_max_left _ _))
    D.hx D.hy D.hz D.hden
  have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by positivity : 0 ≤ Real.sqrt (max D.a D.b) + Real.sqrt (max D.a D.c) +
      Real.sqrt (max D.a D.d))).mpr hroot
  nlinarith only [hcs, hsq]

private lemma equal_two_denominators (r x y z : ℝ) (hr : 0 ≤ r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hden : x + y + z ≤ 1) :
    4 * r / (1 - x) ≤ r / y + r / z := by
  have h := cauchy_two 1 1 y z hy hz
  norm_num at h
  have hm := mul_le_mul_of_nonneg_left h hr
  have hm' : 4 * r / (y + z) ≤ r / y + r / z := by
    convert hm using 1 <;> ring
  exact (div_le_div_of_nonneg_left (by positivity) (add_pos hy hz) (by linarith)).trans hm'

private lemma small_pair_fraction (A x : ℝ)
    (hx : 0 < x) (hxA : x ≤ A) (hA : A ≤ 1 / 5) :
    5 ≤ A / x + 4 * (1 - A) / (1 - x) := by
  have hx1 : 0 < 1 - x := by linarith
  have hp : 0 ≤ (A - x) * (1 - 5 * x) := mul_nonneg (by linarith) (by linarith)
  have hid : (A / x + 4 * (1 - A) / (1 - x) - 5) * (x * (1 - x)) =
      (A - x) * (1 - 5 * x) := by
    field_simp [ne_of_gt hx, ne_of_gt hx1]
    <;> ring
  have hprod : 0 ≤ (A / x + 4 * (1 - A) / (1 - x) - 5) * (x * (1 - x)) := by
    rw [hid]
    exact hp
  have h := nonneg_of_mul_nonneg_left hprod (show 0 < x * (1 - x) by positivity)
  linarith

private lemma pair_root_lower (A : ℝ) (hA : 1 / 5 ≤ A) (hA' : A ≤ 1 / 2) :
    9 / 2 ≤ (Real.sqrt A + 2 * Real.sqrt (1 - A)) ^ 2 := by
  let p := Real.sqrt A
  let q := Real.sqrt (1 - A)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = A := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = 1 - A := Real.sq_sqrt (by linarith)
  have hpq2 : (p * q) ^ 2 = A * (1 - A) := by rw [mul_pow, hp2, hq2]
  have hfactor : 0 ≤ (1 / 2 - A) * (25 * A - 1 / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hsquare : (1 / 2 + 3 * A) ^ 2 ≤ (4 * (p * q)) ^ 2 := by
    nlinarith only [hfactor, hpq2]
  have hprod : 1 / 2 + 3 * A ≤ 4 * (p * q) :=
    (sq_le_sq₀ (by linarith) (by positivity)).mp hsquare
  change 9 / 2 ≤ (p + 2 * q) ^ 2
  nlinarith only [hp2, hq2, hprod]

/-- A two-element cut. -/
theorem pair_cut (D : CutData) :
    9 / 2 ≤ (D.a + D.b) / D.x + (max D.a D.c + max D.b D.d) / D.y +
      (max D.a D.d + max D.b D.c) / D.z := by
  let A := D.a + D.b
  let U := max D.a D.c + max D.b D.d
  let V := max D.a D.d + max D.b D.c
  have hA0 : 0 ≤ A := add_nonneg D.ha D.hb
  have hUA : A ≤ U := add_le_add (le_max_left _ _) (le_max_left _ _)
  have hVA : A ≤ V := add_le_add (le_max_left _ _) (le_max_left _ _)
  have hUc : 1 - A ≤ U := by
    dsimp [A, U]
    linarith [D.hsum, le_max_right D.a D.c, le_max_right D.b D.d]
  have hVc : 1 - A ≤ V := by
    dsimp [A, V]
    linarith [D.hsum, le_max_right D.a D.d, le_max_right D.b D.c]
  change 9 / 2 ≤ A / D.x + U / D.y + V / D.z
  by_cases hlarge : 1 / 2 ≤ A
  · have h₁ := div_le_div_of_nonneg_right hlarge D.hx.le
    have h₂ := div_le_div_of_nonneg_right (hlarge.trans hUA) D.hy.le
    have h₃ := div_le_div_of_nonneg_right (hlarge.trans hVA) D.hz.le
    have hfull := full_cut D
    have hq : (1 / 2 : ℝ) / D.x + (1 / 2) / D.y + (1 / 2) / D.z =
        (1 / D.x + 1 / D.y + 1 / D.z) / 2 := by ring
    nlinarith only [h₁, h₂, h₃, hfull, hq]
  have hAhalf : A ≤ 1 / 2 := le_of_not_ge hlarge
  by_cases hsmall : A ≤ 1 / 5
  · have hremain := equal_two_denominators (1 - A) D.x D.y D.z (by linarith)
      D.hx D.hy D.hz D.hden
    have h₂ := div_le_div_of_nonneg_right hUc D.hy.le
    have h₃ := div_le_div_of_nonneg_right hVc D.hz.le
    have hbound := small_pair_fraction A D.x D.hx D.hx_ab hsmall
    linarith
  have hAmid : 1 / 5 ≤ A := le_of_not_ge hsmall
  have hroot := pair_root_lower A hAmid hAhalf
  have hcs := weighted_three A U V D.x D.y D.z hA0
    (hA0.trans hUA) (hA0.trans hVA) D.hx D.hy D.hz D.hden
  have hsumroot : Real.sqrt A + 2 * Real.sqrt (1 - A) ≤
      Real.sqrt A + Real.sqrt U + Real.sqrt V := by
    linarith [Real.sqrt_le_sqrt hUc, Real.sqrt_le_sqrt hVc]
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hsumroot
  exact hroot.trans (hsq.trans hcs)

/-- A three-element cut, with the first weight omitted. -/
theorem triple_cut (D : CutData) :
    27 / 4 ≤ (1 - min D.a D.b) / D.x + (1 - min D.a D.c) / D.y +
      (1 - min D.a D.d) / D.z := by
  let A := 1 - min D.a D.b
  let B := 1 - min D.a D.c
  let C := 1 - min D.a D.d
  have hAlo : 1 - D.a ≤ A := by dsimp [A]; linarith [min_le_left D.a D.b]
  have hBlo : 1 - D.a ≤ B := by dsimp [B]; linarith [min_le_left D.a D.c]
  have hClo : 1 - D.a ≤ C := by dsimp [C]; linarith [min_le_left D.a D.d]
  have hAhi : A ≤ 1 := by dsimp [A]; exact sub_le_self _ (le_min D.ha D.hb)
  have hBhi : B ≤ 1 := by dsimp [B]; exact sub_le_self _ (le_min D.ha D.hc)
  have hChi : C ≤ 1 := by dsimp [C]; exact sub_le_self _ (le_min D.ha D.hd)
  have hsum : 2 + D.a ≤ A + B + C := by
    dsimp [A, B, C]
    linarith [D.hsum, min_le_right D.a D.b, min_le_right D.a D.c, min_le_right D.a D.d]
  change 27 / 4 ≤ A / D.x + B / D.y + C / D.z
  by_cases hsmall : D.a ≤ 1 / 4
  · have h₁ := div_le_div_of_nonneg_right (show 3 / 4 ≤ A by linarith) D.hx.le
    have h₂ := div_le_div_of_nonneg_right (show 3 / 4 ≤ B by linarith) D.hy.le
    have h₃ := div_le_div_of_nonneg_right (show 3 / 4 ≤ C by linarith) D.hz.le
    have hfull := full_cut D
    have hq : (3 / 4 : ℝ) / D.x + (3 / 4) / D.y + (3 / 4) / D.z =
        (3 / 4) * (1 / D.x + 1 / D.y + 1 / D.z) := by ring
    nlinarith only [h₁, h₂, h₃, hfull, hq]
  have halarge : 1 / 4 ≤ D.a := le_of_not_ge hsmall
  have hroot := triple_root_sum D.a A B C halarge D.ha_half
    hAlo hBlo hClo hAhi hBhi hChi hsum
  have hcs := weighted_three A B C D.x D.y D.z
    (by linarith [D.ha_half]) (by linarith [D.ha_half]) (by linarith [D.ha_half])
    D.hx D.hy D.hz D.hden
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hroot
  have hT : Real.sqrt (3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  nlinarith only [hsq, hcs, hT]

private lemma min_eq_add_sub_max (a b : ℝ) : min a b = a + b - max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

/-- The four cut classes imply the weighted bound for ordered heights.

The six terms are in pair order `01, 02, 03, 12, 13, 23`; opposite
pairs have denominators `x, y, z` respectively. Only the least height
needs a separate nonnegativity assumption. -/
theorem ordered_weighted_bound (D : CutData) (r₀ r₁ r₂ r₃ : ℝ)
    (hr₀ : 0 ≤ r₀) (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (9 / 4) * (r₀ + r₁ + r₂ + r₃) ≤
      (min D.a D.b * r₀ + max D.a D.b * r₁) / D.x +
      (min D.a D.c * r₀ + max D.a D.c * r₂) / D.y +
      (min D.a D.d * r₀ + max D.a D.d * r₃) / D.z +
      (min D.b D.c * r₁ + max D.b D.c * r₂) / D.z +
      (min D.b D.d * r₁ + max D.b D.d * r₃) / D.y +
      (min D.c D.d * r₂ + max D.c D.d * r₃) / D.x := by
  have hpair : 9 / 2 ≤ (D.c + D.d) / D.x +
      (max D.a D.c + max D.b D.d) / D.y +
      (max D.a D.d + max D.b D.c) / D.z := by
    simpa only [CutData.pairSwap, max_comm, add_comm, add_left_comm, add_assoc] using
      pair_cut D.pairSwap
  have hsingle : 9 / 4 ≤ max D.c D.d / D.x + max D.b D.d / D.y + max D.a D.d / D.z := by
    simpa only [CutData.reverse, max_comm] using singleton_cut D.reverse
  have hlayer :
      (min D.a D.b * r₀ + max D.a D.b * r₁) / D.x +
      (min D.a D.c * r₀ + max D.a D.c * r₂) / D.y +
      (min D.a D.d * r₀ + max D.a D.d * r₃) / D.z +
      (min D.b D.c * r₁ + max D.b D.c * r₂) / D.z +
      (min D.b D.d * r₁ + max D.b D.d * r₃) / D.y +
      (min D.c D.d * r₂ + max D.c D.d * r₃) / D.x =
      r₀ * (1 / D.x + 1 / D.y + 1 / D.z) +
      (r₁ - r₀) * ((1 - min D.a D.b) / D.x +
        (1 - min D.a D.c) / D.y + (1 - min D.a D.d) / D.z) +
      (r₂ - r₁) * ((D.c + D.d) / D.x +
        (max D.a D.c + max D.b D.d) / D.y +
        (max D.a D.d + max D.b D.c) / D.z) +
      (r₃ - r₂) * (max D.c D.d / D.x + max D.b D.d / D.y + max D.a D.d / D.z) := by
    have hd : D.d = 1 - D.a - D.b - D.c := by linarith [D.hsum]
    simp only [min_eq_add_sub_max, hd]
    ring
  rw [hlayer]
  have h₀ := mul_le_mul_of_nonneg_left (full_cut D) hr₀
  have h₁ := mul_le_mul_of_nonneg_left (triple_cut D) (sub_nonneg.mpr h₀₁)
  have h₂ := mul_le_mul_of_nonneg_left hpair (sub_nonneg.mpr h₁₂)
  have h₃ := mul_le_mul_of_nonneg_left hsingle (sub_nonneg.mpr h₂₃)
  nlinarith only [h₀, h₁, h₂, h₃]

end ShieldsKazarinoff.NineQuarters
