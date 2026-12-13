module

public import Mathlib

/-!
# Half-angle kernels of enclosing unit vectors

The kernel is the cosine of the half angle between two unit vectors. The
column estimates come from a convex relation witnessing enclosure.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cosine (u v : E) : ℝ := Real.sqrt ((1 + ⟪u, v⟫) / 2)

def Enclosing {N : ℕ} (u : Fin N → E) : Prop :=
  ∃ a : Fin N → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    (∑ i, a i • u i) = 0

def energy {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ) : ℝ :=
  (∑ i, ∑ j, if i ≠ j then x i * x j * cosine (u i) (u j) else 0) / 2

lemma cosine_nonneg (u v : E) : 0 ≤ cosine u v := Real.sqrt_nonneg _

lemma cosine_symm (u v : E) : cosine u v = cosine v u := by
  rw [cosine, cosine, real_inner_comm u v]

lemma cosine_sq (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 * cosine u v ^ 2 = 1 + ⟪u, v⟫ := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  have hrad : 0 ≤ (1 + ⟪u, v⟫) / 2 := by
    linarith [(abs_le.mp h).1]
  rw [cosine, Real.sq_sqrt hrad]
  ring

lemma cosine_le_one (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosine u v ≤ 1 := by
  have h := real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  nlinarith [cosine_sq u v hu hv, cosine_nonneg u v]

lemma cosine_lt_one (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    cosine u v < 1 := by
  have hdist : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq := norm_sub_sq_real u v
  rw [hu, hv] at hsq
  nlinarith [cosine_sq u v hu hv, cosine_nonneg u v]

lemma unit_inner_lt_one (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    ⟪u, v⟫ < 1 := by
  have hdist := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq := norm_sub_sq_real u v
  rw [hu, hv] at hsq
  nlinarith

lemma cosine_self (u : E) (hu : ‖u‖ = 1) : cosine u u = 1 := by
  have h := cosine_sq u u hu hu
  rw [real_inner_self_eq_norm_sq, hu] at h
  nlinarith [cosine_nonneg u u]

lemma cosine_neg (u : E) (hu : ‖u‖ = 1) : cosine u (-u) = 0 := by
  simp [cosine, inner_neg_right, hu]

lemma cosine_eq_half_norm (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosine u v = ‖u + v‖ / 2 := by
  have h := norm_add_sq_real u v
  rw [hu, hv] at h
  nlinarith [cosine_sq u v hu hv, cosine_nonneg u v, norm_nonneg (u + v)]

lemma balance_weight_le_half {N : ℕ} (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : (∑ i, a i) = 1)
    (hb : (∑ i, a i • u i) = 0) (i : Fin N) : a i ≤ 1 / 2 := by
  classical
  have herase : (∑ j ∈ univ.erase i, a j • u j) = -(a i • u i) := by
    have h := Finset.sum_erase_add univ (fun j => a j • u j) (mem_univ i)
    rw [hb] at h
    exact eq_neg_of_add_eq_zero_left h
  have hnorm : a i ≤ ∑ j ∈ univ.erase i, a j := by
    calc
      a i = ‖∑ j ∈ univ.erase i, a j • u j‖ := by
        rw [herase, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i), hu, mul_one]
      _ ≤ ∑ j ∈ univ.erase i, ‖a j • u j‖ := norm_sum_le _ _
      _ = ∑ j ∈ univ.erase i, a j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha j), hu, mul_one]
  have hsum := Finset.sum_erase_add univ a (mem_univ i)
  rw [hs] at hsum
  linarith

/-- Chakerian and Klamkin's bound for the norm of a sum of enclosing unit
vectors, proved by bounding each balancing coefficient by one half.
See [Inequalities for Sums of Distances](https://doi.org/10.1080/00029890.1973.11993433). -/
lemma sum_norm_le_card_sub_two {N : ℕ} (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (henc : Enclosing u) :
    ‖∑ i, u i‖ ≤ (N : ℝ) - 2 := by
  obtain ⟨a, ha, hs, hb⟩ := henc
  have hc : ∀ i, 0 ≤ 1 - 2 * a i := by
    intro i
    linarith [balance_weight_le_half u hu a ha hs hb i]
  have hid : (∑ i, (1 - 2 * a i) • u i) = ∑ i, u i := by
    simp only [sub_smul, one_smul, mul_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hb, smul_zero, sub_zero]
  rw [← hid]
  calc
    _ ≤ ∑ i, ‖(1 - 2 * a i) • u i‖ := norm_sum_le _ _
    _ = ∑ i, (1 - 2 * a i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i), hu, mul_one]
    _ = (N : ℝ) - 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      simp

lemma cosine_column_sq_sum {N : ℕ} (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (w : E) (hw : ‖w‖ = 1) :
    2 * (∑ i, cosine (u i) w ^ 2) = (N : ℝ) + ⟪∑ i, u i, w⟫ := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, (1 + ⟪u i, w⟫) :=
      Finset.sum_congr rfl (fun i _ => cosine_sq (u i) w (hu i) hw)
    _ = _ := by rw [Finset.sum_add_distrib, sum_inner]; simp

lemma cosine_column_sq_le {N : ℕ} (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (henc : Enclosing u)
    (w : E) (hw : ‖w‖ = 1) :
    (∑ i, cosine (u i) w ^ 2) ≤ (N : ℝ) - 1 := by
  have hcol := cosine_column_sq_sum u hu w hw
  have hinner := real_inner_le_norm (∑ i, u i) w
  rw [hw, mul_one] at hinner
  have hsum := sum_norm_le_card_sub_two u hu henc
  linarith

/-- A direction different from every vector gives a strict cross-column
bound as soon as the enclosing subset has at least three elements. -/
lemma cosine_column_sq_lt {N : ℕ} (hN : 3 ≤ N) (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (henc : Enclosing u)
    (w : E) (hw : ‖w‖ = 1) (hd : ∀ i, u i ≠ w) :
    (∑ i, cosine (u i) w ^ 2) < (N : ℝ) - 1 := by
  obtain ⟨a, ha, hs, hb⟩ := henc
  let c : Fin N → ℝ := fun i => 1 - 2 * a i
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    dsimp [c]
    linarith [balance_weight_le_half u hu a ha hs hb i]
  have hcs : (∑ i, c i) = (N : ℝ) - 2 := by
    simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    simp
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hcpos : 0 < ∑ i, c i := by rw [hcs]; linarith
  obtain ⟨i, hi, hip⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hc i)).mp hcpos
  have hid : (∑ j, c j • u j) = ∑ j, u j := by
    simp only [c, sub_smul, one_smul, mul_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hb, smul_zero, sub_zero]
  have hinner : ⟪∑ j, u j, w⟫ < (N : ℝ) - 2 := by
    rw [← hid, sum_inner, ← hcs]
    simp only [real_inner_smul_left]
    apply Finset.sum_lt_sum
    · intro j _
      simpa using mul_le_mul_of_nonneg_left (unit_inner_lt_one (u j) w (hu j) hw (hd j)).le (hc j)
    · refine ⟨i, hi, ?_⟩
      simpa using mul_lt_mul_of_pos_left (unit_inner_lt_one (u i) w (hu i) hw (hd i)) hip
  have hcol := cosine_column_sq_sum u hu w hw
  linarith

lemma energy_nonneg {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ energy u x := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (mul_nonneg (hx i) (hx j)) (cosine_nonneg _ _)
  · exact le_rfl

lemma energy_abs_le {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ) :
    energy u x ≤ energy u (fun i => |x i|) := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · apply mul_le_mul_of_nonneg_right _ (cosine_nonneg _ _)
    calc
      x i * x j ≤ |x i * x j| := le_abs_self _
      _ = |x i| * |x j| := abs_mul _ _
  · exact le_rfl

lemma energy_continuous {N : ℕ} (x : Fin N → ℝ) :
    Continuous (fun u : Fin N → E => energy u x) := by
  unfold energy cosine
  apply Continuous.div_const
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases hij : i ≠ j
  · simp only [ite_eq_left hij]
    fun_prop
  · simpa only [ite_eq_right hij] using (continuous_const : Continuous (fun _ => (0 : ℝ)))

lemma energy_weights_continuous {N : ℕ} (u : Fin N → E) :
    Continuous (energy u) := by
  unfold energy
  apply Continuous.div_const
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases hij : i ≠ j
  · simp only [ite_eq_left hij]
    fun_prop
  · simpa only [ite_eq_right hij] using (continuous_const : Continuous (fun _ => (0 : ℝ)))

lemma energy_reindex {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ)
    (e : Equiv.Perm (Fin N)) : energy (u ∘ e) (x ∘ e) = energy u x := by
  classical
  unfold energy
  congr 1
  calc
    _ = ∑ i, ∑ j, if e i ≠ e j then
        x (e i) * x (e j) * cosine (u (e i)) (u (e j)) else 0 := by
      simp only [Function.comp_apply, ne_eq, e.injective.eq_iff]
    _ = ∑ i, ∑ j, if e i ≠ j then
        x (e i) * x j * cosine (u (e i)) (u j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => if e i ≠ j then
        x (e i) * x j * cosine (u (e i)) (u j) else 0)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, if i ≠ j then
      x i * x j * cosine (u i) (u j) else 0)

lemma sum_squares_reindex {N : ℕ} (x : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    (∑ i, (x (e i)) ^ 2) = ∑ i, x i ^ 2 := Equiv.sum_comp e (fun i => x i ^ 2)

end ShieldsKazarinoff.Angular

namespace ShieldsKazarinoff

/-- A scalar square completion proves the half-angle matrix is positive
semidefinite, including its singular endpoint cases. -/
lemma halfAngle_quadratic_nonneg (a b c X Y Z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdet : a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * c = 1) :
    2 * (a * X * Y + b * X * Z + c * Y * Z) ≤ X ^ 2 + Y ^ 2 + Z ^ 2 := by
  let Q : ℝ := X ^ 2 + Y ^ 2 + Z ^ 2 -
    2 * (a * X * Y + b * X * Z + c * Y * Z)
  have hprod : 0 ≤ 2 * a * b * c := by positivity
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hQ : 0 ≤ Q := by
    by_cases hA : 0 < 1 - a ^ 2
    · have hid : (1 - a ^ 2) * Q =
          ((1 - a ^ 2) * Y - (c + a * b) * Z) ^ 2 +
          (1 - a ^ 2) * (X - a * Y - b * Z) ^ 2 := by
        dsimp [Q]
        linear_combination -(Z ^ 2) * hdet
      have hnonneg : 0 ≤ (1 - a ^ 2) * Q := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hA.le (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hnonneg hA
    · have ha1 : a = 1 := by nlinarith
      have hbc : 0 ≤ 2 * b * c := by positivity
      have hb0 : b = 0 := by rw [ha1] at hdet; nlinarith [sq_nonneg c, hbc]
      have hc0 : c = 0 := by rw [ha1, hb0] at hdet; nlinarith
      dsimp [Q]
      rw [ha1, hb0, hc0]
      nlinarith [sq_nonneg (X - Y), sq_nonneg Z]
  dsimp [Q] at hQ
  linarith

end ShieldsKazarinoff
