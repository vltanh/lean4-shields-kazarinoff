import ShieldsKazarinoff.DeficitData

/-!
# Compact-box maximizers and their elementary first variations

The slope tests are proved directly for quadratics. They require no
differentiation tactic, numerical optimizer, or external certificate.
Uncompiled draft with explicit proof scripts.
-/

noncomputable section

open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff

lemma quadratic_slope_nonpos {a b R : ℝ} (hR : 0 < R)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ R → a * t + b * t ^ 2 ≤ 0) : a ≤ 0 := by
  by_contra hbad
  have ha : 0 < a := lt_of_not_ge hbad
  let t := min R (a / (2 * (|b| + 1)))
  have hden : 0 < 2 * (|b| + 1) := by positivity
  have ht : 0 < t := lt_min hR (div_pos ha hden)
  have htR : t ≤ R := min_le_left _ _
  have htb : t ≤ a / (2 * (|b| + 1)) := min_le_right _ _
  have hscale := (le_div_iff₀ hden).mp htb
  have habs := mul_le_mul_of_nonneg_right (neg_abs_le b) ht.le
  have hslope : 0 < a + b * t := by nlinarith
  have hpos := mul_pos ht hslope
  have hnonpos := hmax t ht.le htR
  nlinarith

lemma quadratic_slope_nonneg {a b R : ℝ} (hR : 0 < R)
    (hmax : ∀ t : ℝ, -R ≤ t → t ≤ 0 → a * t + b * t ^ 2 ≤ 0) : 0 ≤ a := by
  have h : -a ≤ 0 := quadratic_slope_nonpos hR (by
    intro t ht htR
    have hm := hmax (-t) (by linarith) (by linarith)
    nlinarith)
  linarith

def boxGradient (β x : Triple) (i : Fin 3) : ℝ :=
  (∑ j, x j * (triGram β i j + triGram β j i)) +
    boxLambda β * (triCap β i - 2 * x i)

def boxHomogeneous (β v : Triple) : ℝ :=
  (∑ i, ∑ j, v i * v j * triGram β i j) - boxLambda β * ∑ i, (v i) ^ 2

lemma boxValue_continuous (β : Triple) : Continuous (boxValue β) := by
  unfold boxValue
  fun_prop

lemma inDeficitBox_iff_Icc (β x : Triple) :
    InDeficitBox β x ↔ x ∈ Set.Icc (0 : Triple) (triCap β) := by
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨h0, ha⟩ i
    exact ⟨h0 i, ha i⟩

lemma exists_box_maximizer (β : Triple) (ha : ∀ i, 0 ≤ triCap β i) :
    ∃ x : Triple, InDeficitBox β x ∧
      ∀ y : Triple, InDeficitBox β y → boxValue β y ≤ boxValue β x := by
  have hne : (Set.Icc (0 : Triple) (triCap β)).Nonempty :=
    ⟨0, le_rfl, ha⟩
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : Triple) (triCap β))).exists_isMaxOn
      hne (boxValue_continuous β).continuousOn
  refine ⟨x, (inDeficitBox_iff_Icc β x).mpr hx, ?_⟩
  intro y hy
  exact hmax ((inDeficitBox_iff_Icc β y).mp hy)

lemma box_update_identity (β x : Triple) (i : Fin 3) (t : ℝ) :
    boxValue β (Function.update x i (x i + t)) =
      boxValue β x + boxGradient β x i * t + (1 - boxLambda β) * t ^ 2 := by
  fin_cases i <;>
    simp [boxValue, boxGradient, Fin.sum_univ_succ, triGram, Function.update_apply]
  all_goals ring

lemma box_direction_identity (β x v : Triple) (t : ℝ) :
    boxValue β (fun i => x i + t * v i) = boxValue β x +
      t * (∑ i, boxGradient β x i * v i) + t ^ 2 * boxHomogeneous β v := by
  simp only [boxValue, boxGradient, boxHomogeneous, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ring

lemma boxGradient_nonpos_of_lt_cap (β x : Triple) (hx : InDeficitBox β x)
    (hmax : ∀ y, InDeficitBox β y → boxValue β y ≤ boxValue β x)
    (i : Fin 3) (hi : x i < triCap β i) : boxGradient β x i ≤ 0 := by
  apply quadratic_slope_nonpos (sub_pos.mpr hi)
  intro t ht hti
  have hy : InDeficitBox β (Function.update x i (x i + t)) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_same]
      constructor <;> linarith [(hx i).1]
    · simpa [Function.update_of_ne hji] using hx j
  have hm := hmax _ hy
  rw [box_update_identity] at hm
  linarith

lemma boxGradient_nonneg_of_pos (β x : Triple) (hx : InDeficitBox β x)
    (hmax : ∀ y, InDeficitBox β y → boxValue β y ≤ boxValue β x)
    (i : Fin 3) (hi : 0 < x i) : 0 ≤ boxGradient β x i := by
  apply quadratic_slope_nonneg hi
  intro t ht hti
  have hy : InDeficitBox β (Function.update x i (x i + t)) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_same]
      constructor <;> linarith [(hx i).2]
    · simpa [Function.update_of_ne hji] using hx j
  have hm := hmax _ hy
  rw [box_update_identity] at hm
  linarith

lemma boxGradient_eq_zero_of_free (β x : Triple) (hx : InDeficitBox β x)
    (hmax : ∀ y, InDeficitBox β y → boxValue β y ≤ boxValue β x)
    (i : Fin 3) (hi0 : 0 < x i) (hia : x i < triCap β i) :
    boxGradient β x i = 0 :=
  le_antisymm (boxGradient_nonpos_of_lt_cap β x hx hmax i hia)
    (boxGradient_nonneg_of_pos β x hx hmax i hi0)

/-- A feasible nonzero step in a stationary direction already determines
the sign of the quadratic part. This is the free-coordinate Hessian test
without any differentiability infrastructure. -/
lemma boxHomogeneous_nonpos_of_feasible_direction (β x v : Triple)
    (hmax : ∀ y, InDeficitBox β y → boxValue β y ≤ boxValue β x)
    (hstationary : (∑ i, boxGradient β x i * v i) = 0)
    (t : ℝ) (ht : t ≠ 0)
    (hfeasible : InDeficitBox β (fun i => x i + t * v i)) :
    boxHomogeneous β v ≤ 0 := by
  have hm := hmax _ hfeasible
  rw [box_direction_identity, hstationary, mul_zero, add_zero] at hm
  have hprod : t ^ 2 * boxHomogeneous β v ≤ t ^ 2 * 0 := by linarith
  exact (mul_le_mul_left (sq_pos_of_ne_zero ht)).mp hprod

end ShieldsKazarinoff
