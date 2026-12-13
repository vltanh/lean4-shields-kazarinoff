module

public import ShieldsKazarinoff.DeficitLift

/-! # The Gram matrix forced by a positive three-vector relation -/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

lemma balanced_pair_inner {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u v w : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hbal : a • u + b • v + c • w = 0) :
    ⟪u, v⟫ = (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
  have he : a • u + b • v = -(c • w) :=
    eq_neg_of_add_eq_zero_left hbal
  have hn := congrArg (fun z : E3 => ‖z‖ ^ 2) he
  simp only [norm_add_sq_real, norm_neg, norm_smul, hu, hv, hw,
    mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right] at hn
  apply (eq_div_iff (ne_of_gt (by positivity : 0 < 2 * a * b))).2
  nlinarith only [hn]

namespace DeficitData

lemma inner_eq_triGram (d : DeficitData) (i j : Fin 3) :
    ⟪d.v i, d.v j⟫ = triGram d.beta i j := by
  have hbal : d.beta 0 • d.v 0 + d.beta 1 • d.v 1 + d.beta 2 • d.v 2 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using d.balance
  have h01 := balanced_pair_inner (d.beta_pos 0) (d.beta_pos 1)
    (d.v_norm 0) (d.v_norm 1) (d.v_norm 2) hbal
  have h02 := balanced_pair_inner (d.beta_pos 0) (d.beta_pos 2)
    (d.v_norm 0) (d.v_norm 2) (d.v_norm 1) (by
      calc
        d.beta 0 • d.v 0 + d.beta 2 • d.v 2 + d.beta 1 • d.v 1 =
            d.beta 0 • d.v 0 + d.beta 1 • d.v 1 + d.beta 2 • d.v 2 := by abel
        _ = 0 := hbal)
  have h12 := balanced_pair_inner (d.beta_pos 1) (d.beta_pos 2)
    (d.v_norm 1) (d.v_norm 2) (d.v_norm 0) (by
      calc
        d.beta 1 • d.v 1 + d.beta 2 • d.v 2 + d.beta 0 • d.v 0 =
            d.beta 0 • d.v 0 + d.beta 1 • d.v 1 + d.beta 2 • d.v 2 := by abel
        _ = 0 := hbal)
  have h10 := (real_inner_comm (d.v 0) (d.v 1)).trans h01
  have h20 := (real_inner_comm (d.v 0) (d.v 2)).trans h02
  have h21 := (real_inner_comm (d.v 1) (d.v 2)).trans h12
  have hn0 := ne_of_gt (d.beta_pos 0)
  have hn1 := ne_of_gt (d.beta_pos 1)
  have hn2 := ne_of_gt (d.beta_pos 2)
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [triGram, Fin.sum_univ_succ, real_inner_self_eq_norm_sq, d.v_norm]
  all_goals
    first
    | exact h01
    | exact h02
    | exact h10
    | exact h12
    | exact h20
    | exact h21
    | (rw [h01]; field_simp [hn0, hn1, hn2]; ring)
    | (rw [h02]; field_simp [hn0, hn1, hn2]; ring)
    | (rw [h10]; field_simp [hn0, hn1, hn2]; ring)
    | (rw [h12]; field_simp [hn0, hn1, hn2]; ring)
    | (rw [h20]; field_simp [hn0, hn1, hn2]; ring)
    | (rw [h21]; field_simp [hn0, hn1, hn2]; ring)

lemma horizontal_norm_sq (d : DeficitData) (x : Triple) :
    ‖∑ i, x i • d.v i‖ ^ 2 =
      ∑ i, ∑ j, x i * x j * triGram d.beta i j := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, d.inner_eq_triGram, mul_assoc]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  rw [← d.inner_eq_triGram, real_inner_comm, d.inner_eq_triGram]

lemma gram_kernel (d : DeficitData) (i : Fin 3) :
    ∑ j, triGram d.beta i j * d.beta j = 0 := by
  have h := congrArg (fun z : E3 => ⟪d.v i, z⟫) d.balance
  simpa only [inner_sum, real_inner_smul_right, inner_zero_right,
    d.inner_eq_triGram, mul_comm] using h

lemma cap_eq_triCap (d : DeficitData)
    (h : ∀ i, 0 < triCap d.beta i) (i : Fin 3) :
    d.cap i = triCap d.beta i := by
  exact max_eq_right (le_of_lt (h i))

lemma horizontal_in_box (d : DeficitData)
    (h : ∀ i, 0 < triCap d.beta i) : InDeficitBox d.beta d.horizontal := by
  intro i
  exact ⟨d.horizontal_nonneg i,
    by simpa [d.cap_eq_triCap h i] using d.horizontal_le_cap i⟩

lemma liftedValue_eq_boxValue (d : DeficitData)
    (h : ∀ i, 0 < triCap d.beta i) :
    d.liftedValue = boxValue d.beta d.horizontal := by
  dsimp [liftedValue, capSum, horizontalVector, boxValue, boxLambda]
  simp only [d.cap_eq_triCap h, d.horizontal_norm_sq]

end DeficitData
end ShieldsKazarinoff
