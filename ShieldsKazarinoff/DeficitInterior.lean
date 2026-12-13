module

public import ShieldsKazarinoff.DeficitGram
public import ShieldsKazarinoff.DeficitCritical
public import ShieldsKazarinoff.DeficitOptimization

/-! # Fully interior critical points, including normalization -/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace DeficitInterior

lemma ratio_cap_interval (p : ℝ) (hp : 0 < p)
    (hcap : 0 < kappa - p - 1 / p) :
    Real.sqrt 2 - 1 < p ∧ p < Real.sqrt 2 + 1 := by
  have hid : p * (kappa - p - 1 / p) = kappa * p - p ^ 2 - 1 := by
    field_simp [ne_of_gt hp]
  have hpoly : 0 < kappa * p - p ^ 2 - 1 := by
    rw [← hid]
    exact mul_pos hp hcap
  constructor
  · by_contra hbad
    have hprod := mul_nonneg
      (show 0 ≤ Real.sqrt 2 - 1 - p by linarith)
      (show 0 ≤ Real.sqrt 2 + 1 - p by linarith)
    dsimp [kappa] at hpoly
    nlinarith [sqrt_two_sq]
  · by_contra hbad
    have hprod := mul_nonneg
      (show 0 ≤ p - Real.sqrt 2 - 1 by linarith)
      (show 0 ≤ p - Real.sqrt 2 + 1 by linarith)
    dsimp [kappa] at hpoly
    nlinarith [sqrt_two_sq]

lemma geometric_mean_parameters (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpCap : 0 < kappa - p - 1 / p) (hqCap : 0 < kappa - q - 1 / q) :
    let t := Real.sqrt (p * q)
    0 < t ∧ t ≤ 2 * Real.sqrt 2 ∧ 2 * t ≤ p + q ∧
      0 < kappa - t - 1 / t := by
  dsimp
  let t : ℝ := Real.sqrt (p * q)
  have ht : 0 < t := Real.sqrt_pos.2 (mul_pos hp hq)
  have ht2 : t ^ 2 = p * q := Real.sq_sqrt (le_of_lt (mul_pos hp hq))
  obtain ⟨hpl, hpu⟩ := ratio_cap_interval p hp hpCap
  obtain ⟨hql, hqu⟩ := ratio_cap_interval q hq hqCap
  have hlo : 0 < Real.sqrt 2 - 1 := by linarith [sqrt_two_gt_seven_fifths]
  have hhi : 0 < Real.sqrt 2 + 1 := by positivity
  have hpql : (Real.sqrt 2 - 1) ^ 2 < p * q := by
    have h₁ := mul_pos (sub_pos.mpr hpl) hq
    have h₂ := mul_pos hlo (sub_pos.mpr hql)
    nlinarith only [h₁, h₂]
  have hpqu : p * q < (Real.sqrt 2 + 1) ^ 2 := by
    have h₁ := mul_pos (sub_pos.mpr hpu) hq
    have h₂ := mul_pos hhi (sub_pos.mpr hqu)
    nlinarith only [h₁, h₂]
  have htl : Real.sqrt 2 - 1 < t := by
    by_contra hbad
    have hprod := mul_nonneg
      (show 0 ≤ Real.sqrt 2 - 1 - t by linarith)
      (show 0 ≤ Real.sqrt 2 - 1 + t by linarith)
    nlinarith only [hprod, hpql, ht2]
  have htu : t < Real.sqrt 2 + 1 := by
    by_contra hbad
    have hprod := mul_nonneg
      (show 0 ≤ t - (Real.sqrt 2 + 1) by linarith)
      (show 0 ≤ t + (Real.sqrt 2 + 1) by linarith)
    nlinarith only [hprod, hpqu, ht2]
  have hu : 2 * t ≤ p + q := by
    by_contra hbad
    have hprod := mul_pos
      (show 0 < 2 * t - (p + q) by linarith)
      (show 0 < 2 * t + (p + q) by positivity)
    nlinarith [sq_nonneg (p - q)]
  have hsmall : t ≤ 2 * Real.sqrt 2 := by
    linarith [sqrt_two_gt_seven_fifths]
  have hd : 0 < kappa - t - 1 / t := by
    have hprod := mul_pos (sub_pos.mpr htu) (sub_pos.mpr htl)
    have hpoly : 0 < kappa * t - t ^ 2 - 1 := by
      dsimp [kappa]
      nlinarith [sqrt_two_sq]
    have hid : t * (kappa - t - 1 / t) = kappa * t - t ^ 2 - 1 := by
      field_simp [ne_of_gt ht]
    have hp : 0 < t * (kappa - t - 1 / t) := by rw [hid]; exact hpoly
    exact (mul_pos_iff_of_pos_left ht).mp hp
  exact ⟨ht, hsmall, hu, hd⟩

theorem normalized_product_bound (β : Triple) (hβ : ∀ i, 0 < β i)
    (ha : ∀ i, 0 < triCap β i) (i : Fin 3) :
    (∑ j, triCap β j) * triCap β i *
      ((∑ j, β j * triCap β j) / β i) / (4 * Real.sqrt 2) ≤ interiorConstant := by
  let p : ℝ := β (i + 1) / β i
  let q : ℝ := β (i + 2) / β i
  let t : ℝ := Real.sqrt (p * q)
  let u : ℝ := p + q
  have hp : 0 < p := div_pos (hβ _) (hβ _)
  have hq : 0 < q := div_pos (hβ _) (hβ _)
  have hn0 := ne_of_gt (hβ 0)
  have hn1 := ne_of_gt (hβ 1)
  have hn2 := ne_of_gt (hβ 2)
  have hpId : kappa - p - 1 / p = triCap β (i + 2) := by
    dsimp [p, triCap, triCoefficient]
    fin_cases i <;> norm_num
    all_goals
      field_simp [hn0, hn1, hn2]
      ring
  have hqId : kappa - q - 1 / q = triCap β (i + 1) := by
    dsimp [q, triCap, triCoefficient]
    fin_cases i <;> norm_num
    all_goals
      field_simp [hn0, hn1, hn2]
      ring
  have hpCap : 0 < kappa - p - 1 / p := by rw [hpId]; exact ha _
  have hqCap : 0 < kappa - q - 1 / q := by rw [hqId]; exact ha _
  obtain ⟨ht, ht', hu, hd⟩ := geometric_mean_parameters p q hp hq hpCap hqCap
  have ht2 : t ^ 2 = p * q := Real.sq_sqrt (le_of_lt (mul_pos hp hq))
  have haId : triCap β i = DeficitCritical.interiorCap t u := by
    dsimp [DeficitCritical.interiorCap]
    rw [ht2]
    dsimp [u, p, q, triCap, triCoefficient]
    field_simp [ne_of_gt (hβ i), ne_of_gt (hβ (i + 1)), ne_of_gt (hβ (i + 2))]
    ring
  have hAId : (∑ j, triCap β j) = DeficitCritical.interiorSum t u := by
    dsimp [DeficitCritical.interiorSum]
    rw [ht2]
    dsimp [u, p, q, triCap, triCoefficient]
    fin_cases i <;> norm_num [Fin.sum_univ_succ]
    all_goals
      field_simp [hn0, hn1, hn2]
      ring
  have hBId : (∑ j, β j * triCap β j) / β i =
      DeficitCritical.interiorWeightedSum t u := by
    dsimp [DeficitCritical.interiorWeightedSum]
    rw [ht2]
    dsimp [u, p, q, triCap, triCoefficient]
    fin_cases i <;> norm_num [Fin.sum_univ_succ]
    all_goals
      field_simp [hn0, hn1, hn2]
      ring
  rw [haId, hAId, hBId]
  apply DeficitCritical.interior_normalized_bound t u ht ht' hu
  · rw [← haId]
    exact ha i
  · rw [← hAId]
    exact Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty
  · rw [← hBId]
    exact div_pos (Finset.sum_pos (fun j _ => mul_pos (hβ j) (ha j))
      Finset.univ_nonempty) (hβ i)
  · exact hd

lemma gram_symm (β : Triple) (i j : Fin 3) : triGram β i j = triGram β j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [triGram, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    congr 1 <;> ring

lemma gradient_eq_inner (d : DeficitData) (x : Triple) (i : Fin 3) :
    boxGradient d.beta x i =
      2 * ⟪d.v i, ∑ j, x j • d.v j⟫ +
        boxLambda d.beta * (triCap d.beta i - 2 * x i) := by
  have hs (j : Fin 3) : triGram d.beta j i = triGram d.beta i j := gram_symm _ _ _
  have hi : (∑ j, x j * triGram d.beta i j) =
      ⟪d.v i, ∑ j, x j • d.v j⟫ := by
    simp only [inner_sum, real_inner_smul_right, d.inner_eq_triGram]
  simp only [boxGradient, hs, mul_add, Finset.sum_add_distrib]
  rw [hi]
  ring

lemma critical_identities (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple)
    (hcrit : ∀ i, boxGradient d.beta x i = 0) :
    (∑ i, d.beta i * x i) = (∑ i, d.beta i * triCap d.beta i) / 2 ∧
    boxValue d.beta x = (boxLambda d.beta / 2) * ∑ i, triCap d.beta i * x i := by
  let W : E3 := ∑ i, x i • d.v i
  have hg (i : Fin 3) : 2 * ⟪d.v i, W⟫ +
      boxLambda d.beta * (triCap d.beta i - 2 * x i) = 0 := by
    rw [← gradient_eq_inner]
    exact hcrit i
  have hlam : 0 < boxLambda d.beta := by
    exact div_pos (Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty) sqrt_two_pos
  have hbalance : (∑ i, d.beta i * ⟪d.v i, W⟫) = 0 := by
    calc
      _ = ⟪∑ i, d.beta i • d.v i, W⟫ := by
        simp only [sum_inner, real_inner_smul_left]
      _ = 0 := by rw [d.balance]; simp
  have hnorm : (∑ i, x i * ⟪d.v i, W⟫) = ‖W‖ ^ 2 := by
    calc
      _ = ⟪W, W⟫ := by
        dsimp [W]
        simp only [sum_inner, real_inner_smul_left]
      _ = _ := real_inner_self_eq_norm_sq W
  have hβsum : 2 * (∑ i, d.beta i * ⟪d.v i, W⟫) +
      boxLambda d.beta * ((∑ i, d.beta i * triCap d.beta i) -
        2 * (∑ i, d.beta i * x i)) = 0 := by
    calc
      _ = ∑ i, d.beta i * (2 * ⟪d.v i, W⟫ +
          boxLambda d.beta * (triCap d.beta i - 2 * x i)) := by
        simp only [Fin.sum_univ_succ]
        ring
      _ = 0 := by simp [hg]
  have hxsum : 2 * ‖W‖ ^ 2 + boxLambda d.beta *
      ((∑ i, triCap d.beta i * x i) - 2 * (∑ i, x i ^ 2)) = 0 := by
    rw [← hnorm]
    calc
      _ = ∑ i, x i * (2 * ⟪d.v i, W⟫ +
          boxLambda d.beta * (triCap d.beta i - 2 * x i)) := by
        simp only [Fin.sum_univ_succ]
        ring
      _ = 0 := by simp [hg]
  have hbox : boxValue d.beta x = ‖W‖ ^ 2 + boxLambda d.beta *
      ((∑ i, triCap d.beta i * x i) - ∑ i, x i ^ 2) := by
    rw [boxValue, ← d.horizontal_norm_sq x]
    dsimp [W]
    congr 1
    congr 1
    simp only [Fin.sum_univ_succ]
    ring
  constructor
  · rw [hbalance, mul_zero, zero_add] at hβsum
    have hz := (mul_eq_zero.mp hβsum).resolve_left (ne_of_gt hlam)
    linarith only [hz]
  · nlinarith only [hbox, hxsum]

theorem critical_value_le_constant (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) (x : Triple) (hx : InDeficitBox d.beta x)
    (hcrit : ∀ i, boxGradient d.beta x i = 0) :
    boxValue d.beta x ≤ interiorConstant := by
  obtain ⟨hweight, hvalue⟩ := critical_identities d ha x hcrit
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => triCap d.beta j / d.beta j) Finset.univ_nonempty
  let M : ℝ := triCap d.beta i / d.beta i
  have hterm (j : Fin 3) : triCap d.beta j * x j ≤ M * d.beta j * x j := by
    have hc : triCap d.beta j ≤ M * d.beta j :=
      (div_le_iff₀ (d.beta_pos j)).1 (hi j (Finset.mem_univ j))
    exact mul_le_mul_of_nonneg_right hc (hx j).1
  have hsum : (∑ j, triCap d.beta j * x j) ≤ M * ∑ j, d.beta j * x j := by
    calc
      _ ≤ ∑ j, M * d.beta j * x j := Finset.sum_le_sum fun j _ => hterm j
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  have hlam : 0 ≤ boxLambda d.beta / 2 := by
    have hA : 0 < ∑ j, triCap d.beta j :=
      Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty
    exact div_nonneg (div_nonneg hA.le sqrt_two_pos.le) (by norm_num)
  calc
    boxValue d.beta x = (boxLambda d.beta / 2) * ∑ j, triCap d.beta j * x j := hvalue
    _ ≤ (boxLambda d.beta / 2) * (M * ∑ j, d.beta j * x j) :=
      mul_le_mul_of_nonneg_left hsum hlam
    _ = (∑ j, triCap d.beta j) * triCap d.beta i *
        ((∑ j, d.beta j * triCap d.beta j) / d.beta i) / (4 * Real.sqrt 2) := by
      rw [hweight]
      dsimp [boxLambda, M]
      ring
    _ ≤ interiorConstant := normalized_product_bound d.beta d.beta_pos ha i

end DeficitInterior
end ShieldsKazarinoff
