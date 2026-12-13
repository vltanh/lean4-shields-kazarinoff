import ShieldsKazarinoff.ShieldsFacetNineQuarters

/-!
# Strict nine-quarters cuts from strict triangle caps

Uncompiled source draft. A common factor enlarges the three scalar
denominators while preserving every `CutData` hypothesis. The existing
non-strict scalar theorem then gives a strict bound for the original
denominators whenever the height sum is positive.

For positive balancing coefficients and distinct unit directions, the
strict triangle inequalities and strict Hlawka inequality supply all
strict scalar hypotheses. No rank or finite-dimensional hypothesis is
used. The positive-cosine assumption excludes antipodal pairs and keeps
the original pair denominators positive.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.NineQuarters
open FiniteGeometry

private lemma divide_rescaled (n x r : ℝ) : n / (x / r) = r * (n / x) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hr : r = 0
  · simp [hr]
  field_simp [hx, hr]
  <;> ring

/-- Strict scalar caps permit one common enlargement of all denominators.
The unchanged weights still satisfy the original weak cut hypotheses. -/
private lemma exists_strict_rescaling (D : CutData)
    (hden : D.x + D.y + D.z < 1)
    (hxab : D.x < D.a + D.b) (hxcd : D.x < D.c + D.d)
    (hyac : D.y < D.a + D.c) (hybd : D.y < D.b + D.d)
    (hzad : D.z < D.a + D.d) (hzbc : D.z < D.b + D.c) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      D.x + D.y + D.z ≤ r ∧
      D.x ≤ (D.a + D.b) * r ∧ D.x ≤ (D.c + D.d) * r ∧
      D.y ≤ (D.a + D.c) * r ∧ D.y ≤ (D.b + D.d) * r ∧
      D.z ≤ (D.a + D.d) * r ∧ D.z ≤ (D.b + D.c) * r := by
  have hab : 0 < D.a + D.b := D.hx.trans hxab
  have hcd : 0 < D.c + D.d := D.hx.trans hxcd
  have hac : 0 < D.a + D.c := D.hy.trans hyac
  have hbd : 0 < D.b + D.d := D.hy.trans hybd
  have had : 0 < D.a + D.d := D.hz.trans hzad
  have hbc : 0 < D.b + D.c := D.hz.trans hzbc
  have hxab' : D.x / (D.a + D.b) < 1 :=
    (div_lt_one hab).mpr hxab
  have hxcd' : D.x / (D.c + D.d) < 1 :=
    (div_lt_one hcd).mpr hxcd
  have hyac' : D.y / (D.a + D.c) < 1 :=
    (div_lt_one hac).mpr hyac
  have hybd' : D.y / (D.b + D.d) < 1 :=
    (div_lt_one hbd).mpr hybd
  have hzad' : D.z / (D.a + D.d) < 1 :=
    (div_lt_one had).mpr hzad
  have hzbc' : D.z / (D.b + D.c) < 1 :=
    (div_lt_one hbc).mpr hzbc
  let m₁ := max (D.x / (D.a + D.b)) (D.x / (D.c + D.d))
  let m₂ := max (D.y / (D.a + D.c)) (D.y / (D.b + D.d))
  let m₃ := max (D.z / (D.a + D.d)) (D.z / (D.b + D.c))
  let m := max (D.x + D.y + D.z) (max m₁ (max m₂ m₃))
  have hm₁ : m₁ < 1 := max_lt_iff.mpr ⟨hxab', hxcd'⟩
  have hm₂ : m₂ < 1 := max_lt_iff.mpr ⟨hyac', hybd'⟩
  have hm₃ : m₃ < 1 := max_lt_iff.mpr ⟨hzad', hzbc'⟩
  have hm : m < 1 :=
    max_lt_iff.mpr ⟨hden, max_lt_iff.mpr ⟨hm₁, max_lt_iff.mpr ⟨hm₂, hm₃⟩⟩⟩
  let r := (m + 1) / 2
  have hmr : m < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hsumr : D.x + D.y + D.z < r :=
    lt_of_le_of_lt (le_max_left _ _) hmr
  have hr0 : 0 < r :=
    (show 0 < D.x + D.y + D.z by linarith [D.hx, D.hy, D.hz]).trans hsumr
  have htail : max m₁ (max m₂ m₃) < r :=
    lt_of_le_of_lt (le_max_right _ _) hmr
  have hm₁r : m₁ < r := lt_of_le_of_lt (le_max_left _ _) htail
  have hm₂₃r : max m₂ m₃ < r := lt_of_le_of_lt (le_max_right _ _) htail
  have hm₂r : m₂ < r := lt_of_le_of_lt (le_max_left _ _) hm₂₃r
  have hm₃r : m₃ < r := lt_of_le_of_lt (le_max_right _ _) hm₂₃r
  have hxab_r : D.x / (D.a + D.b) < r :=
    lt_of_le_of_lt (le_max_left _ _) hm₁r
  have hxcd_r : D.x / (D.c + D.d) < r :=
    lt_of_le_of_lt (le_max_right _ _) hm₁r
  have hyac_r : D.y / (D.a + D.c) < r :=
    lt_of_le_of_lt (le_max_left _ _) hm₂r
  have hybd_r : D.y / (D.b + D.d) < r :=
    lt_of_le_of_lt (le_max_right _ _) hm₂r
  have hzad_r : D.z / (D.a + D.d) < r :=
    lt_of_le_of_lt (le_max_left _ _) hm₃r
  have hzbc_r : D.z / (D.b + D.c) < r :=
    lt_of_le_of_lt (le_max_right _ _) hm₃r
  refine ⟨r, hr0, hr1, hsumr.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_comm] using ((div_lt_iff₀ hab).mp hxab_r).le
  · simpa only [mul_comm] using ((div_lt_iff₀ hcd).mp hxcd_r).le
  · simpa only [mul_comm] using ((div_lt_iff₀ hac).mp hyac_r).le
  · simpa only [mul_comm] using ((div_lt_iff₀ hbd).mp hybd_r).le
  · simpa only [mul_comm] using ((div_lt_iff₀ had).mp hzad_r).le
  · simpa only [mul_comm] using ((div_lt_iff₀ hbc).mp hzbc_r).le

/-- Strict scalar cut bound. No squared-norm identity is needed after the
strict cap and strict denominator-sum hypotheses have been supplied. -/
theorem ordered_weighted_bound_strict (D : CutData)
    (hden : D.x + D.y + D.z < 1)
    (hxab : D.x < D.a + D.b) (hxcd : D.x < D.c + D.d)
    (hyac : D.y < D.a + D.c) (hybd : D.y < D.b + D.d)
    (hzad : D.z < D.a + D.d) (hzbc : D.z < D.b + D.c)
    (r₀ r₁ r₂ r₃ : ℝ)
    (hr₀ : 0 ≤ r₀) (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃)
    (hH : 0 < r₀ + r₁ + r₂ + r₃) :
    (9 / 4) * (r₀ + r₁ + r₂ + r₃) <
      (min D.a D.b * r₀ + max D.a D.b * r₁) / D.x +
      (min D.a D.c * r₀ + max D.a D.c * r₂) / D.y +
      (min D.a D.d * r₀ + max D.a D.d * r₃) / D.z +
      (min D.b D.c * r₁ + max D.b D.c * r₂) / D.z +
      (min D.b D.d * r₁ + max D.b D.d * r₃) / D.y +
      (min D.c D.d * r₂ + max D.c D.d * r₃) / D.x := by
  obtain ⟨r, hr0, hr1, hsumr, hxab_r, hxcd_r, hyac_r, hybd_r, hzad_r, hzbc_r⟩ :=
    exists_strict_rescaling D hden hxab hxcd hyac hybd hzad hzbc
  let D' : CutData :=
    { a := D.a
      b := D.b
      c := D.c
      d := D.d
      x := D.x / r
      y := D.y / r
      z := D.z / r
      ha := D.ha
      hb := D.hb
      hc := D.hc
      hd := D.hd
      hsum := D.hsum
      ha_half := D.ha_half
      hb_half := D.hb_half
      hc_half := D.hc_half
      hd_half := D.hd_half
      hx := div_pos D.hx hr0
      hy := div_pos D.hy hr0
      hz := div_pos D.hz hr0
      hden := by
        have heq : D.x / r + D.y / r + D.z / r = (D.x + D.y + D.z) / r := by
          ring
        rw [heq]
        apply (div_le_iff₀ hr0).mpr
        simpa only [one_mul] using hsumr
      hx_ab := (div_le_iff₀ hr0).mpr hxab_r
      hx_cd := (div_le_iff₀ hr0).mpr hxcd_r
      hy_ac := (div_le_iff₀ hr0).mpr hyac_r
      hy_bd := (div_le_iff₀ hr0).mpr hybd_r
      hz_ad := (div_le_iff₀ hr0).mpr hzad_r
      hz_bc := (div_le_iff₀ hr0).mpr hzbc_r }
  let B :=
      (min D.a D.b * r₀ + max D.a D.b * r₁) / D.x +
      (min D.a D.c * r₀ + max D.a D.c * r₂) / D.y +
      (min D.a D.d * r₀ + max D.a D.d * r₃) / D.z +
      (min D.b D.c * r₁ + max D.b D.c * r₂) / D.z +
      (min D.b D.d * r₁ + max D.b D.d * r₃) / D.y +
      (min D.c D.d * r₂ + max D.c D.d * r₃) / D.x
  have hl := ordered_weighted_bound D' r₀ r₁ r₂ r₃ hr₀ h₀₁ h₁₂ h₂₃
  have hscale :
      (min D'.a D'.b * r₀ + max D'.a D'.b * r₁) / D'.x +
      (min D'.a D'.c * r₀ + max D'.a D'.c * r₂) / D'.y +
      (min D'.a D'.d * r₀ + max D'.a D'.d * r₃) / D'.z +
      (min D'.b D'.c * r₁ + max D'.b D'.c * r₂) / D'.z +
      (min D'.b D'.d * r₁ + max D'.b D'.d * r₃) / D'.y +
      (min D'.c D'.d * r₂ + max D'.c D'.d * r₃) / D'.x = r * B := by
    dsimp only [D', B]
    simp only [divide_rescaled]
    ring
  rw [hscale] at hl
  have hA : 0 < (9 / 4 : ℝ) * (r₀ + r₁ + r₂ + r₃) :=
    mul_pos (by norm_num) hH
  have hB : 0 < B := by
    by_contra hn
    have hBn : B ≤ 0 := le_of_not_gt hn
    have hprod : r * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le hBn
    linarith
  have hgap : r * B < B := by
    nlinarith only [mul_pos (sub_pos.mpr hr1) hB]
  exact hl.trans_lt hgap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive weights on distinct unit directions make every direct pair
cap strict. This statement does not need the balancing relation. -/
lemma pairNorm_lt_of_distinct (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 < a i)
    (hne : Function.Injective u) (i j : Fin 4) (hij : i ≠ j) :
    pairNorm u a i j < a i + a j := by
  exact Hlawka.norm_add_lt_of_unit_ne (u i) (u j) (hu i) (hu j)
    (hne.ne hij) (a i) (a j) (ha i) (ha j)

private theorem ordered_normal_bound_strict (u : Fin 4 → E) (a h : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 < a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j))
    (hne : Function.Injective u)
    (hh : ∀ i, 0 ≤ h i) (hord : Monotone h) (hH : 0 < ∑ i, h i) :
    (9 / 4 : ℝ) * (∑ i, h i) < pairSum (pairLower u a h) := by
  let D := geometricCutData u a hu (fun i => (ha i).le) hs hb hcos
  have h01 : h 0 ≤ h 1 := hord (by decide)
  have h02 : h 0 ≤ h 2 := hord (by decide)
  have h03 : h 0 ≤ h 3 := hord (by decide)
  have h12 : h 1 ≤ h 2 := hord (by decide)
  have h13 : h 1 ≤ h 3 := hord (by decide)
  have h23 : h 2 ≤ h 3 := hord (by decide)
  have hH' : 0 < h 0 + h 1 + h 2 + h 3 := by
    simpa only [Fin.sum_univ_four] using hH
  obtain ⟨hd01, hd02, hd03⟩ := opposite_pair_norms u a hb
  have hcap (i j : Fin 4) (hij : i ≠ j) : pairNorm u a i j < a i + a j :=
    pairNorm_lt_of_distinct u a hu ha hne i j hij
  have hden : D.x + D.y + D.z < 1 := by
    exact Hlawka.balanced_unit_pair_norm_sum_lt_one u a hu ha hs hb
      (hne.ne (by decide : (0 : Fin 4) ≠ 1))
      (hne.ne (by decide : (2 : Fin 4) ≠ 3))
  have hxab : D.x < D.a + D.b := hcap 0 1 (by decide)
  have hxcd : D.x < D.c + D.d := by
    change pairNorm u a 0 1 < a 2 + a 3
    rw [hd01]
    exact hcap 2 3 (by decide)
  have hyac : D.y < D.a + D.c := hcap 0 2 (by decide)
  have hybd : D.y < D.b + D.d := by
    change pairNorm u a 0 2 < a 1 + a 3
    rw [hd02]
    exact hcap 1 3 (by decide)
  have hzad : D.z < D.a + D.d := hcap 0 3 (by decide)
  have hzbc : D.z < D.b + D.c := by
    change pairNorm u a 0 3 < a 1 + a 2
    rw [hd03]
    exact hcap 1 2 (by decide)
  have hl := ordered_weighted_bound_strict D hden hxab hxcd hyac hybd hzad hzbc
    (h 0) (h 1) (h 2) (h 3) (hh 0) h01 h12 h23 hH'
  convert hl using 1
  · simp only [Fin.sum_univ_four]
  · rw [pairSum_fin_four _ (pairLower_symm u a h)]
    dsimp only [pairLower]
    rw [ordered_pair_numerator _ _ _ _ h01,
      ordered_pair_numerator _ _ _ _ h02,
      ordered_pair_numerator _ _ _ _ h03,
      ordered_pair_numerator _ _ _ _ h12,
      ordered_pair_numerator _ _ _ _ h13,
      ordered_pair_numerator _ _ _ _ h23,
      ← hd03, ← hd02, ← hd01]
    rfl

/-- Strict nine-quarters lower bound for positive balancing weights on
four distinct unit directions. The heights may vanish individually;
only their total must be positive. No spanning or rank assumption is
required. -/
theorem normal_bound_strict (u : Fin 4 → E) (a h : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 < a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j))
    (hne : Function.Injective u)
    (hh : ∀ i, 0 ≤ h i) (hH : 0 < ∑ i, h i) :
    (9 / 4 : ℝ) * (∑ i, h i) < pairSum (pairLower u a h) := by
  let σ := Tuple.sort h
  have hsp : (∑ i, a (σ i)) = 1 := (Equiv.sum_comp σ a).trans hs
  have hbp : (∑ i, a (σ i) • u (σ i)) = 0 :=
    (Equiv.sum_comp σ (fun i => a i • u i)).trans hb
  have hcp : ∀ i j, i ≠ j → 0 < Angular.cosine (u (σ i)) (u (σ j)) := by
    intro i j hij
    exact hcos (σ i) (σ j) (σ.injective.ne hij)
  have hnep : Function.Injective (u ∘ σ) := by
    intro i j hij
    exact σ.injective (hne hij)
  have hsum : (∑ i, (h ∘ σ) i) = ∑ i, h i := Equiv.sum_comp σ h
  have hHp : 0 < ∑ i, (h ∘ σ) i := by
    rw [hsum]
    exact hH
  have hl := ordered_normal_bound_strict (u ∘ σ) (a ∘ σ) (h ∘ σ)
    (fun i => hu (σ i)) (fun i => ha (σ i)) hsp hbp hcp hnep
    (fun i => hh (σ i)) (Tuple.monotone_sort h) hHp
  have hpairs : pairSum (pairLower (u ∘ σ) (a ∘ σ) (h ∘ σ)) =
      pairSum (pairLower u a h) := pairSum_permute (pairLower u a h) σ
  rwa [hsum, hpairs] at hl

end ShieldsKazarinoff.NineQuarters
