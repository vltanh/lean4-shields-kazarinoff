import ShieldsKazarinoff.DeficitData

/-! # Permutation and scale identities for the three deficit coefficients

Uncompiled source draft. The symmetric formula makes the permutation
invariance independent of the cyclic indexing used in the definition.
-/

noncomputable section
open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff.DeficitSymmetry

lemma coefficient_symmetric (β : Triple) (hβ : ∀ i, 0 < β i) (i : Fin 3) :
    triCoefficient β i = β i * ((∑ j, β j ^ 2) - β i ^ 2) / (∏ j, β j) := by
  have h0 := ne_of_gt (hβ 0)
  have h1 := ne_of_gt (hβ 1)
  have h2 := ne_of_gt (hβ 2)
  fin_cases i <;> simp [triCoefficient, Fin.sum_univ_succ, Fin.prod_univ_succ]
  all_goals field_simp [h0, h1, h2] <;> ring

lemma coefficient_perm (β : Triple) (hβ : ∀ i, 0 < β i)
    (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    triCoefficient (β ∘ e) i = triCoefficient β (e i) := by
  rw [coefficient_symmetric (β ∘ e) (fun j => hβ (e j)),
    coefficient_symmetric β hβ]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp e (fun j => β j ^ 2), Equiv.prod_comp e β]

lemma coefficient_smul (β : Triple) (hβ : ∀ i, 0 < β i)
    (c : ℝ) (hc : c ≠ 0) (i : Fin 3) :
    triCoefficient (fun j => c * β j) i = triCoefficient β i := by
  unfold triCoefficient
  field_simp [hc, ne_of_gt (hβ (i + 1)), ne_of_gt (hβ (i + 2))]
  ring

lemma gram_perm (β : Triple) (e : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    triGram (β ∘ e) i j = triGram β (e i) (e j) := by
  unfold triGram
  simp only [Function.comp_apply, e.injective.eq_iff,
    Equiv.sum_comp e (fun j => β j ^ 2)]

lemma cap_perm (β : Triple) (hβ : ∀ i, 0 < β i)
    (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    triCap (β ∘ e) i = triCap β (e i) := by
  simp only [triCap, coefficient_perm β hβ e]

lemma lambda_perm (β : Triple) (hβ : ∀ i, 0 < β i)
    (e : Equiv.Perm (Fin 3)) : boxLambda (β ∘ e) = boxLambda β := by
  simp only [boxLambda, cap_perm β hβ e, Equiv.sum_comp e (triCap β)]

lemma value_perm (β x : Triple) (hβ : ∀ i, 0 < β i)
    (e : Equiv.Perm (Fin 3)) : boxValue (β ∘ e) (x ∘ e) = boxValue β x := by
  unfold boxValue
  simp only [Function.comp_apply, gram_perm β e, cap_perm β hβ e, lambda_perm β hβ e]
  rw [show (∑ i, ∑ j, x (e i) * x (e j) * triGram β (e i) (e j)) =
      (∑ i, ∑ j, x i * x j * triGram β i j) by
    calc
      _ = ∑ i, ∑ j, x (e i) * x j * triGram β (e i) j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp e (fun j => x (e i) * x j * triGram β (e i) j)
      _ = _ := Equiv.sum_comp e (fun i => ∑ j, x i * x j * triGram β i j)]
  rw [Equiv.sum_comp e (fun i => x i * (triCap β i - x i))]

lemma box_perm (β x : Triple) (hβ : ∀ i, 0 < β i)
    (e : Equiv.Perm (Fin 3)) : InDeficitBox (β ∘ e) (x ∘ e) ↔ InDeficitBox β x := by
  simp only [InDeficitBox, Function.comp_apply, cap_perm β hβ e]
  constructor
  · intro h i
    simpa only [e.apply_symm_apply] using h (e.symm i)
  · intro h i
    exact h (e i)

lemma exists_perm_first_sorted (β : Triple) (i : Fin 3) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ β (e 2) ≤ β (e 1) := by
  let f : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hf : f 0 = i := Equiv.swap_apply_left _ _
  by_cases h : β (f 2) ≤ β (f 1)
  · exact ⟨f, hf, h⟩
  · refine ⟨(Equiv.swap 1 2).trans f, ?_, ?_⟩
    · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using hf
    · simpa only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using (le_of_not_ge h)

lemma ratio_monotone (r b : ℝ) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbr : b ≤ r) :
    b + 1 / b ≤ r + 1 / r := by
  have hrp : 0 < r := by linarith
  have hbp : 0 < b := by linarith
  have hprod : 0 ≤ r * b - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hb)]
  have hid : (r + 1 / r) - (b + 1 / b) =
      (r - b) * (r * b - 1) / (r * b) := by
    field_simp [ne_of_gt hrp, ne_of_gt hbp]
    ring
  have hright : 0 ≤ (r - b) * (r * b - 1) / (r * b) := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hbr) hprod) (mul_pos hrp hbp).le
  linarith

lemma inner_ratio_le_outer (r b : ℝ) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbr : b ≤ r) :
    r / b + b / r ≤ r + 1 / r := by
  have hrp : 0 < r := by linarith
  have hbp : 0 < b := by linarith
  have hrb : 0 ≤ r ^ 2 - b := by nlinarith [mul_nonneg hrp.le (by linarith : 0 ≤ r - 1)]
  have hid : (r + 1 / r) - (r / b + b / r) =
      (b - 1) * (r ^ 2 - b) / (r * b) := by
    field_simp [ne_of_gt hrp, ne_of_gt hbp]
    ring
  have hright : 0 ≤ (b - 1) * (r ^ 2 - b) / (r * b) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hb) hrb) (mul_pos hrp hbp).le
  linarith

end ShieldsKazarinoff.DeficitSymmetry

namespace ShieldsKazarinoff.DeficitData

def reindex (d : DeficitData) (e : Equiv.Perm (Fin 3)) : DeficitData where
  beta := d.beta ∘ e
  beta_pos i := d.beta_pos (e i)
  v := d.v ∘ e
  v_norm i := d.v_norm (e i)
  balance := (Equiv.sum_comp e (fun i => d.beta i • d.v i)).trans d.balance
  axis := d.axis
  axis_norm := d.axis_norm
  orthogonal i := d.orthogonal (e i)
  scale := d.scale ∘ e
  scale_pos i := d.scale_pos (e i)
  scale_le_one i := d.scale_le_one (e i)
  vertical := d.vertical ∘ e
  pythagoras i := d.pythagoras (e i)

end ShieldsKazarinoff.DeficitData
