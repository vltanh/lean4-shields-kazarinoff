module

public import ShieldsKazarinoff.AngularGeneralFinite

/-!
# Base and boundary estimates for the angular inequality

An enclosing prefix supplies the induction hypothesis. The cosine-column
bound controls its contribution with the omitted direction.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma general_balanced_gram_det_zero (u v w : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (a b c : ℝ) (hs : 0 < a + b + c)
    (hbal : a • u + b • v + c • w = 0) :
    1 + 2 * ⟪u, v⟫ * ⟪u, w⟫ * ⟪v, w⟫ -
      ⟪u, v⟫ ^ 2 - ⟪u, w⟫ ^ 2 - ⟪v, w⟫ ^ 2 = 0 := by
  have h0 := congrArg (fun X : E => ⟪u, X⟫) hbal
  have h1 := congrArg (fun X : E => ⟪v, X⟫) hbal
  have h2 := congrArg (fun X : E => ⟪w, X⟫) hbal
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq, hu, hv, hw, one_pow, mul_one] at h0 h1 h2
  rw [real_inner_comm u v] at h1
  rw [real_inner_comm u w, real_inner_comm v w] at h2
  let D : ℝ := 1 + 2 * ⟪u, v⟫ * ⟪u, w⟫ * ⟪v, w⟫ -
    ⟪u, v⟫ ^ 2 - ⟪u, w⟫ ^ 2 - ⟪v, w⟫ ^ 2
  have haD : a * D = 0 := by
    dsimp [D]
    linear_combination (1 - ⟪v, w⟫ ^ 2) * h0 +
      (⟪u, w⟫ * ⟪v, w⟫ - ⟪u, v⟫) * h1 +
      (⟪u, v⟫ * ⟪v, w⟫ - ⟪u, w⟫) * h2
  have hbD : b * D = 0 := by
    dsimp [D]
    linear_combination (⟪u, w⟫ * ⟪v, w⟫ - ⟪u, v⟫) * h0 +
      (1 - ⟪u, w⟫ ^ 2) * h1 +
      (⟪u, v⟫ * ⟪u, w⟫ - ⟪v, w⟫) * h2
  have hcD : c * D = 0 := by
    dsimp [D]
    linear_combination (⟪u, v⟫ * ⟪v, w⟫ - ⟪u, w⟫) * h0 +
      (⟪u, v⟫ * ⟪u, w⟫ - ⟪v, w⟫) * h1 +
      (1 - ⟪u, v⟫ ^ 2) * h2
  have hD : (a + b + c) * D = 0 := by linear_combination haD + hbD + hcD
  exact (mul_eq_zero.mp hD).resolve_left (ne_of_gt hs)

lemma general_three_cosine_identity (u : Fin 3 → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) :
    cosine (u 0) (u 1) ^ 2 + cosine (u 0) (u 2) ^ 2 + cosine (u 1) (u 2) ^ 2 +
      2 * cosine (u 0) (u 1) * cosine (u 0) (u 2) * cosine (u 1) (u 2) = 1 := by
  have hn := sum_norm_le_card_sub_two u hu he
  norm_num only [Nat.cast_ofNat, Fin.sum_univ_three] at hn
  obtain ⟨a, ha, hs, hb⟩ := he
  have hs' : 0 < a 0 + a 1 + a 2 := by
    have h : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three] using hs
    linarith
  have hb' : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 = 0 := by
    simpa [Fin.sum_univ_three] using hb
  have hnorm : ‖u 0 + u 1 + u 2‖ ^ 2 =
      3 + 2 * (⟪u 0, u 1⟫ + ⟪u 0, u 2⟫ + ⟪u 1, u 2⟫) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu, hu, hu]
    ring
  have hsum : ⟪u 0, u 1⟫ + ⟪u 0, u 2⟫ + ⟪u 1, u 2⟫ ≤ -1 := by
    nlinarith [norm_nonneg (u 0 + u 1 + u 2)]
  have hdet := general_balanced_gram_det_zero (u 0) (u 1) (u 2)
    (hu 0) (hu 1) (hu 2) (a 0) (a 1) (a 2) hs' hb'
  have h01 := cosine_sq (u 0) (u 1) (hu 0) (hu 1)
  have h02 := cosine_sq (u 0) (u 2) (hu 0) (hu 2)
  have h12 := cosine_sq (u 1) (u 2) (hu 1) (hu 2)
  have hg01 : ⟪u 0, u 1⟫ = 2 * cosine (u 0) (u 1) ^ 2 - 1 := by linarith
  have hg02 : ⟪u 0, u 2⟫ = 2 * cosine (u 0) (u 2) ^ 2 - 1 := by linarith
  have hg12 : ⟪u 1, u 2⟫ = 2 * cosine (u 1) (u 2) ^ 2 - 1 := by linarith
  have hleft : 0 ≤ 1 - cosine (u 0) (u 1) ^ 2 - cosine (u 0) (u 2) ^ 2 -
      cosine (u 1) (u 2) ^ 2 := by linarith
  have hright : 0 ≤ 2 * cosine (u 0) (u 1) * cosine (u 0) (u 2) *
      cosine (u 1) (u 2) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (cosine_nonneg _ _)) (cosine_nonneg _ _)) (cosine_nonneg _ _)
  have hsquares :
      (1 - cosine (u 0) (u 1) ^ 2 - cosine (u 0) (u 2) ^ 2 -
        cosine (u 1) (u 2) ^ 2) ^ 2 =
      (2 * cosine (u 0) (u 1) * cosine (u 0) (u 2) * cosine (u 1) (u 2)) ^ 2 := by
    rw [hg01, hg02, hg12] at hdet
    linear_combination -(1 / 4 : ℝ) * hdet
  have hh := (sq_eq_sq₀ hleft hright).mp hsquares
  linarith

lemma general_two_energy_le (u : Fin 2 → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 2 → ℝ) : energy u x ≤ 0 := by
  have hn := sum_norm_le_card_sub_two u hu he
  norm_num only [Nat.cast_ofNat, sub_self, Fin.sum_univ_two] at hn
  have hz : ‖u 0 + u 1‖ = 0 := le_antisymm hn (norm_nonneg _)
  have hc : cosine (u 0) (u 1) = 0 := by
    rw [cosine_eq_half_norm _ _ (hu 0) (hu 1), hz, zero_div]
  simp [energy, Fin.sum_univ_two, hc, cosine_symm (u 1) (u 0)]

lemma general_three_energy_le (u : Fin 3 → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin 3 → ℝ) : energy u x ≤ (1 / 2 : ℝ) * ∑ i, x i ^ 2 := by
  have hh := ShieldsKazarinoff.halfAngle_quadratic_nonneg
    (cosine (u 0) (u 1)) (cosine (u 0) (u 2)) (cosine (u 1) (u 2))
    (x 0) (x 1) (x 2) (cosine_nonneg _ _) (cosine_nonneg _ _) (cosine_nonneg _ _)
    (general_three_cosine_identity u hu he)
  simp only [energy, Fin.sum_univ_three] at ⊢
  norm_num
  rw [cosine_symm (u 1) (u 0), cosine_symm (u 2) (u 0), cosine_symm (u 2) (u 1)]
  nlinarith only [hh]

lemma energy_prefix_split {n : ℕ} (u : Fin (n + 1) → E) (x : Fin (n + 1) → ℝ) :
    energy u x = energy (fun i : Fin n => u i.castSucc) (fun i => x i.castSucc) +
      x (Fin.last n) * ∑ i : Fin n, x i.castSucc * cosine (u i.castSucc) (u (Fin.last n)) := by
  classical
  have hrow : (∑ i : Fin n, x i.castSucc * x (Fin.last n) *
      cosine (u i.castSucc) (u (Fin.last n))) =
      x (Fin.last n) * ∑ i : Fin n, x i.castSucc * cosine (u i.castSucc) (u (Fin.last n)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcol : (∑ i : Fin n, x (Fin.last n) * x i.castSucc *
      cosine (u (Fin.last n)) (u i.castSucc)) =
      x (Fin.last n) * ∑ i : Fin n, x i.castSucc * cosine (u i.castSucc) (u (Fin.last n)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cosine_symm (u (Fin.last n)) (u i.castSucc)]
    ring
  have hlast (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  simp only [energy, Fin.sum_univ_castSucc, ite_eq_left (Fin.castSucc_ne_last _),
    ite_eq_left (hlast _), ne_eq, Fin.castSucc_inj, not_true_eq_false, ite_false, add_zero,
    Finset.sum_add_distrib, hrow, hcol]
  ring

/-- A square completion bounds the contribution of the omitted direction. -/
lemma scalar_column_completion (k A B y : ℝ) (hk : 0 < k) (hB : B ^ 2 ≤ k * A) :
    2 * y * B ≤ A + k * y ^ 2 := by
  have hh : 0 ≤ k * (A + k * y ^ 2 - 2 * y * B) := by
    nlinarith only [hB, sq_nonneg (B - k * y)]
  have hg := nonneg_of_mul_nonneg_right hh hk
  linarith

lemma scalar_column_completion_strict (k A B y : ℝ) (hk : 0 < k)
    (hB : B ^ 2 < k * A) : 2 * y * B < A + k * y ^ 2 := by
  have hh : 0 < k * (A + k * y ^ 2 - 2 * y * B) := by
    nlinarith only [hB, sq_nonneg (B - k * y)]
  have hg := (mul_pos_iff_of_pos_left hk).mp hh
  linarith

lemma general_energy_le_of_enclosing_prefix {n : ℕ} (hn : 2 ≤ n)
    (u : Fin (n + 1) → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing (fun i : Fin n => u i.castSucc)) (x : Fin (n + 1) → ℝ)
    (hind : energy (fun i : Fin n => u i.castSucc) (fun i => x i.castSucc) ≤
      ((n : ℝ) - 2) / 2 * ∑ i : Fin n, x i.castSucc ^ 2) :
    energy u x ≤ (((n + 1 : ℕ) : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  let A : ℝ := ∑ i : Fin n, x i.castSucc ^ 2
  let B : ℝ := ∑ i : Fin n, x i.castSucc * cosine (u i.castSucc) (u (Fin.last n))
  let C : ℝ := ∑ i : Fin n, cosine (u i.castSucc) (u (Fin.last n)) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : C ≤ (n : ℝ) - 1 := cosine_column_sq_le _ (fun i => hu i.castSucc)
    he _ (hu (Fin.last n))
  have hCS : B ^ 2 ≤ A * C := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hB : B ^ 2 ≤ ((n : ℝ) - 1) * A := by
    nlinarith only [hCS, mul_le_mul_of_nonneg_left hC hA]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < (n : ℝ) - 1 := by linarith
  have hcross := scalar_column_completion ((n : ℝ) - 1) A B (x (Fin.last n)) hk hB
  rw [energy_prefix_split, Fin.sum_univ_castSucc]
  norm_num only [Nat.cast_add, Nat.cast_one]
  change _ + x (Fin.last n) * B ≤ _
  change _ ≤ ((n : ℝ) - 2) / 2 * A at hind
  change _ ≤ _ * (A + x (Fin.last n) ^ 2)
  nlinarith only [hind, hcross]

lemma general_energy_lt_of_enclosing_prefix {n : ℕ} (hn : 3 ≤ n)
    (u : Fin (n + 1) → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing (fun i : Fin n => u i.castSucc))
    (hd : Pairwise (fun i j => u i ≠ u j)) (x : Fin (n + 1) → ℝ)
    (hx : ∀ i, 0 < x i)
    (hind : energy (fun i : Fin n => u i.castSucc) (fun i => x i.castSucc) ≤
      ((n : ℝ) - 2) / 2 * ∑ i : Fin n, x i.castSucc ^ 2) :
    energy u x < (((n + 1 : ℕ) : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  let A : ℝ := ∑ i : Fin n, x i.castSucc ^ 2
  let B : ℝ := ∑ i : Fin n, x i.castSucc * cosine (u i.castSucc) (u (Fin.last n))
  let C : ℝ := ∑ i : Fin n, cosine (u i.castSucc) (u (Fin.last n)) ^ 2
  let : NeZero n := ⟨by omega⟩
  have hA : 0 < A := Finset.sum_pos (fun i _ => sq_pos_of_pos (hx i.castSucc))
    Finset.univ_nonempty
  have hC : C < (n : ℝ) - 1 := cosine_column_sq_lt hn _ (fun i => hu i.castSucc)
    he _ (hu (Fin.last n)) (fun i => hd (Fin.castSucc_ne_last i))
  have hCS : B ^ 2 ≤ A * C := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hB : B ^ 2 < ((n : ℝ) - 1) * A := by
    nlinarith only [hCS, mul_lt_mul_of_pos_left hC hA]
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < (n : ℝ) - 1 := by linarith
  have hcross := scalar_column_completion_strict ((n : ℝ) - 1) A B (x (Fin.last n)) hk hB
  rw [energy_prefix_split, Fin.sum_univ_castSucc]
  norm_num only [Nat.cast_add, Nat.cast_one]
  change _ + x (Fin.last n) * B < _
  change _ ≤ ((n : ℝ) - 2) / 2 * A at hind
  change _ < _ * (A + x (Fin.last n) ^ 2)
  nlinarith only [hind, hcross]

end ShieldsKazarinoff.Angular

