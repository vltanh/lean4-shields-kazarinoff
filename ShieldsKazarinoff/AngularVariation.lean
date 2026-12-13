import ShieldsKazarinoff.AngularJet
import ShieldsKazarinoff.AngularFeasible

/-! # The common-translation second variation

All derivative coefficients below are obtained from the explicit rational
square-root formula for normalized directions. The trace identity is proved
for an arbitrary finite orthonormal basis, with the tetrahedral case as a
specialization. Source-only draft; no executable certificate is involved.
-/

noncomputable section
open Set Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftInnerFirst (u w v : E) : ℝ :=
  (1 - ⟪u, w⟫_ℝ) * (⟪u, v⟫_ℝ + ⟪w, v⟫_ℝ)

def shiftInnerSecond (u w v : E) : ℝ :=
  2 * ‖v‖ ^ 2 * (1 - ⟪u, w⟫_ℝ) +
    (3 * ⟪u, w⟫_ℝ - 2) * (⟪u, v⟫_ℝ ^ 2 + ⟪w, v⟫_ℝ ^ 2) +
    (2 * ⟪u, w⟫_ℝ - 4) * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ

def shiftCosineFirst (u w v : E) : ℝ :=
  shiftInnerFirst u w v / (4 * cosine u w)

def shiftCosineSecond (u w v : E) : ℝ :=
  shiftInnerSecond u w v / (4 * cosine u w) -
    shiftInnerFirst u w v ^ 2 / (16 * cosine u w ^ 3)

lemma shift_norm_formula (u v : E) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖u + t • v‖ = Real.sqrt
      (1 + (2 * ⟪u, v⟫_ℝ) * t + ‖v‖ ^ 2 * t ^ 2) := by
  have hh : 1 + (2 * ⟪u, v⟫_ℝ) * t + ‖v‖ ^ 2 * t ^ 2 =
      ‖u + t • v‖ ^ 2 := by
    rw [norm_add_sq_real, hu, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hh, Real.sqrt_sq (norm_nonneg _)]

lemma jet_inverse_shift_norm (a c : ℝ) :
    Jet2 (fun t : ℝ => (Real.sqrt (1 + (2 * a) * t + c * t ^ 2))⁻¹)
      1 (-a) (3 * a ^ 2 - c) := by
  have hs := (Jet2.quadratic 1 (2 * a) c).sqrt (by norm_num : (0 : ℝ) < 1)
  have hs' : Jet2 (fun t : ℝ => Real.sqrt (1 + (2 * a) * t + c * t ^ 2))
      1 a (c - a ^ 2) := by
    convert hs using 1 <;> norm_num <;> ring
  have hi := hs'.inv (by norm_num : (1 : ℝ) ≠ 0)
  convert hi using 1 <;> norm_num <;> ring

lemma jet_shift_inner (u w v : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    Jet2 (fun t : ℝ =>
      ⟪‖u + t • v‖⁻¹ • (u + t • v),
        ‖w + t • v‖⁻¹ • (w + t • v)⟫_ℝ)
      ⟪u, w⟫_ℝ (shiftInnerFirst u w v) (shiftInnerSecond u w v) := by
  let s : ℝ := ⟪u, w⟫_ℝ
  let a : ℝ := ⟪u, v⟫_ℝ
  let b : ℝ := ⟪w, v⟫_ℝ
  let c : ℝ := ‖v‖ ^ 2
  have h := ((Jet2.quadratic s (a + b) c).mul (jet_inverse_shift_norm a c)).mul
    (jet_inverse_shift_norm b c)
  have hnum (t : ℝ) : ⟪u + t • v, w + t • v⟫_ℝ =
      s + (a + b) * t + c * t ^ 2 := by
    dsimp [s, a, b, c]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm w v]
    ring
  have heq : (fun t : ℝ =>
      (s + (a + b) * t + c * t ^ 2) *
        (Real.sqrt (1 + (2 * a) * t + c * t ^ 2))⁻¹ *
        (Real.sqrt (1 + (2 * b) * t + c * t ^ 2))⁻¹) =
      (fun t : ℝ =>
        ⟪‖u + t • v‖⁻¹ • (u + t • v),
          ‖w + t • v‖⁻¹ • (w + t • v)⟫_ℝ) := by
    funext t
    rw [real_inner_smul_left, real_inner_smul_right,
      hnum, shift_norm_formula u v hu t, shift_norm_formula w v hw t]
    dsimp [s, a, b, c]
    ring
  rw [heq] at h
  convert h using 1 <;> dsimp [s, a, b, c, shiftInnerFirst, shiftInnerSecond] <;> ring

lemma jet_shift_cosine (u w v : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hc : 0 < cosine u w) :
    Jet2 (fun t : ℝ => cosine
      (‖u + t • v‖⁻¹ • (u + t • v))
      (‖w + t • v‖⁻¹ • (w + t • v)))
      (cosine u w) (shiftCosineFirst u w v) (shiftCosineSecond u w v) := by
  have hr : 0 < (1 + ⟪u, w⟫_ℝ) / 2 := by
    have hsq := cosine_sq u w hu hw
    nlinarith [sq_pos_of_pos hc]
  have h := Jet2.const_mul (1 / 2 : ℝ)
    ((Jet2.const 1).add (jet_shift_inner u w v hu hw))
  have h' := h.coefficients
    (show (1 / 2 : ℝ) * (1 + ⟪u, w⟫_ℝ) = (1 + ⟪u, w⟫_ℝ) / 2 by ring)
    rfl rfl
  have hs := h'.sqrt hr
  have hne := ne_of_gt hc
  refine (hs.congr ?_).coefficients ?_ ?_ ?_
  · exact Eventually.of_forall (fun t => by
      simp only [cosine]
      congr 1
      ring)
  · rfl
  · dsimp [shiftCosineFirst]
    change (1 / 2 : ℝ) * (0 + shiftInnerFirst u w v) / (2 * cosine u w) = _
    field_simp [hne]
    ring
  · dsimp [shiftCosineSecond]
    change (1 / 2 : ℝ) * (0 + shiftInnerSecond u w v) / (2 * cosine u w) -
      ((1 / 2 : ℝ) * (0 + shiftInnerFirst u w v)) ^ 2 / (4 * cosine u w ^ 3) = _
    field_simp [hne]
    ring

lemma sum_inner_basis_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : E) :
    (∑ i, ⟪u, b i⟫_ℝ ^ 2) = ‖u‖ ^ 2 := by
  calc
    _ = ∑ i, ⟪u, b i⟫_ℝ * ⟪b i, u⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) u]
      ring
    _ = ‖u‖ ^ 2 := by rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

lemma sum_inner_basis_mul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u w : E) :
    (∑ i, ⟪u, b i⟫_ℝ * ⟪w, b i⟫_ℝ) = ⟪u, w⟫_ℝ := by
  calc
    _ = ∑ i, ⟪u, b i⟫_ℝ * ⟪b i, w⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) w]
    _ = _ := b.sum_inner_mul_inner u w

lemma shiftInnerFirst_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (∑ l, shiftInnerFirst u w (b l) ^ 2) =
      2 * (1 - ⟪u, w⟫_ℝ) ^ 2 * (1 + ⟪u, w⟫_ℝ) := by
  have hp (l : ι) : shiftInnerFirst u w (b l) ^ 2 =
      (1 - ⟪u, w⟫_ℝ) ^ 2 * ⟪u, b l⟫_ℝ ^ 2 +
      (2 * (1 - ⟪u, w⟫_ℝ) ^ 2) * (⟪u, b l⟫_ℝ * ⟪w, b l⟫_ℝ) +
      (1 - ⟪u, w⟫_ℝ) ^ 2 * ⟪w, b l⟫_ℝ ^ 2 := by
    dsimp [shiftInnerFirst]
    ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inner_basis_sq, sum_inner_basis_mul, hu, hw]
  ring

lemma shiftInnerSecond_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (∑ l, shiftInnerSecond u w (b l)) =
      2 * (1 - ⟪u, w⟫_ℝ) * ((Fintype.card ι : ℝ) - 2 - ⟪u, w⟫_ℝ) := by
  have hp (l : ι) : shiftInnerSecond u w (b l) =
      2 * (1 - ⟪u, w⟫_ℝ) +
      (3 * ⟪u, w⟫_ℝ - 2) * ⟪u, b l⟫_ℝ ^ 2 +
      (3 * ⟪u, w⟫_ℝ - 2) * ⟪w, b l⟫_ℝ ^ 2 +
      (2 * ⟪u, w⟫_ℝ - 4) * (⟪u, b l⟫_ℝ * ⟪w, b l⟫_ℝ) := by
    dsimp [shiftInnerSecond]
    rw [b.norm_eq_one]
    ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inner_basis_sq, sum_inner_basis_mul, hu, hw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The dimension-dependent trace is the analytic maximum principle. -/
theorem shiftCosineSecond_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hc : 0 < cosine u w) :
    (∑ l, shiftCosineSecond u w (b l)) =
      (1 - ⟪u, w⟫_ℝ) * (2 * (Fintype.card ι : ℝ) - 5 - ⟪u, w⟫_ℝ) /
        (4 * cosine u w) := by
  simp only [shiftCosineSecond, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [shiftInnerSecond_trace b u w hu hw, shiftInnerFirst_trace b u w hu hw]
  have hsq := cosine_sq u w hu hw
  have hn : cosine u w ≠ 0 := ne_of_gt hc
  calc
    _ = (1 - ⟪u, w⟫_ℝ) * (2 * (Fintype.card ι : ℝ) - 5 - ⟪u, w⟫_ℝ) /
          (4 * cosine u w) +
        (1 - ⟪u, w⟫_ℝ) ^ 2 * (2 * cosine u w ^ 2 - (1 + ⟪u, w⟫_ℝ)) /
          (8 * cosine u w ^ 3) := by field_simp [hn]; ring
    _ = _ := by rw [hsq]; ring

theorem tetra_shiftCosineSecond_trace (u w : E3)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hc : 0 < cosine u w) :
    (∑ l : Fin 3, shiftCosineSecond u w (EuclideanSpace.basisFun (Fin 3) ℝ l)) =
      (1 - ⟪u, w⟫_ℝ) ^ 2 / (4 * cosine u w) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 3 - 5 = 1 by norm_num,
    pow_two] using shiftCosineSecond_trace (EuclideanSpace.basisFun (Fin 3) ℝ) u w hu hw hc

def shiftEnergyFirst {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ) (v : E) : ℝ :=
  (∑ i, ∑ j, if i ≠ j then x i * x j * shiftCosineFirst (u i) (u j) v else 0) / 2

def shiftEnergySecond {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ) (v : E) : ℝ :=
  (∑ i, ∑ j, if i ≠ j then x i * x j * shiftCosineSecond (u i) (u j) v else 0) / 2

lemma jet_shift_energy {N : ℕ} (u : Fin N → E) (x : Fin N → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i j, i ≠ j → 0 < cosine (u i) (u j)) (v : E) :
    Jet2 (fun t => energy (normalizedShift u v t) x)
      (energy u x) (shiftEnergyFirst u x v) (shiftEnergySecond u x v) := by
  classical
  have hp (i j : Fin N) : Jet2
      (fun t => if i ≠ j then x i * x j * cosine (normalizedShift u v t i)
        (normalizedShift u v t j) else 0)
      (if i ≠ j then x i * x j * cosine (u i) (u j) else 0)
      (if i ≠ j then x i * x j * shiftCosineFirst (u i) (u j) v else 0)
      (if i ≠ j then x i * x j * shiftCosineSecond (u i) (u j) v else 0) := by
    by_cases hij : i = j
    · simpa [hij] using Jet2.const (0 : ℝ)
    · simpa only [hij, if_true, normalizedShift] using
        Jet2.const_mul (x i * x j) (jet_shift_cosine (u i) (u j) v (hu i) (hu j) (hc i j hij))
  have h := Jet2.finite_sum Finset.univ _ _ _ _ (fun i _ =>
    Jet2.finite_sum Finset.univ _ _ _ _ (fun j _ => hp i j))
  have hs := Jet2.const_mul (1 / 2 : ℝ) h
  refine (hs.congr ?_).coefficients ?_ ?_ ?_
  · exact Eventually.of_forall (fun t => by dsimp [energy]; ring)
  · dsimp [energy]
    ring
  · dsimp [shiftEnergyFirst]
    ring
  · dsimp [shiftEnergySecond]
    ring

theorem tetra_shiftEnergySecond_trace_pos (u : Config) (x : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hx : ∀ i, 0 < x i)
    (hd : Pairwise (fun i j => u i ≠ u j))
    (hc : ∀ i j, i ≠ j → 0 < cosine (u i) (u j)) :
    0 < ∑ l : Fin 3,
      shiftEnergySecond u x (EuclideanSpace.basisFun (Fin 3) ℝ l) := by
  classical
  have htrace : (∑ l : Fin 3,
      shiftEnergySecond u x (EuclideanSpace.basisFun (Fin 3) ℝ l)) =
      (∑ i, ∑ j, if i ≠ j then x i * x j *
        ((1 - ⟪u i, u j⟫_ℝ) ^ 2 / (4 * cosine (u i) (u j))) else 0) / 2 := by
    simp only [shiftEnergySecond, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_true, ← Finset.mul_sum]
      rw [tetra_shiftCosineSecond_trace (u i) (u j) (hu i) (hu j) (hc i j hij)]
  rw [htrace]
  apply div_pos _ (by norm_num)
  have hp (i j : Fin 4) (hij : i ≠ j) : 0 < x i * x j *
      ((1 - ⟪u i, u j⟫_ℝ) ^ 2 / (4 * cosine (u i) (u j))) := by
    have hdist := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hd hij)))
    have hsq := norm_sub_sq_real (u i) (u j)
    simp only [hu] at hsq
    have hgap : 0 < 1 - ⟪u i, u j⟫_ℝ := by nlinarith
    exact mul_pos (mul_pos (hx i) (hx j))
      (div_pos (sq_pos_of_pos hgap) (mul_pos (by norm_num) (hc i j hij)))
  apply Finset.sum_pos' _ ⟨0, Finset.mem_univ 0, ?_⟩
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs with hij
    · exact (hp i j hij).le
    · exact le_rfl
  · apply Finset.sum_pos' _ ⟨1, Finset.mem_univ 1, ?_⟩
    · intro j _
      split_ifs with hij
      · exact (hp 0 j hij).le
      · exact le_rfl
    · simpa using hp 0 1 (by norm_num)

end ShieldsKazarinoff.Angular
