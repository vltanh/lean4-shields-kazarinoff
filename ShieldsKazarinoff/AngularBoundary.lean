module

public import ShieldsKazarinoff.AngularGeneralBoundary

/-!
# The triangular boundary of the tetrahedral angular inequality

The enclosing triple satisfies the triangular angular inequality. Finite
Cauchy–Schwarz bounds the contribution from the fourth vector.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Angular

lemma energy_four_split (u : Config) (x : Fin 4 → ℝ) :
    energy u x =
      x 0 * x 1 * cosine (u 0) (u 1) +
      x 0 * x 2 * cosine (u 0) (u 2) +
      x 1 * x 2 * cosine (u 1) (u 2) +
      x 3 * (∑ i : Fin 3, x i.castSucc * cosine (u i.castSucc) (u 3)) := by
  simp only [energy, Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num
  rw [cosine_symm (u 1) (u 0), cosine_symm (u 2) (u 0),
    cosine_symm (u 2) (u 1), cosine_symm (u 3) (u 0),
    cosine_symm (u 3) (u 1), cosine_symm (u 3) (u 2)]
  ring

lemma enclosing_first_three_quadratic (u : Config) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing (fun i : Fin 3 => u i.castSucc)) (x : Fin 4 → ℝ) :
    2 * (x 0 * x 1 * cosine (u 0) (u 1) +
      x 0 * x 2 * cosine (u 0) (u 2) +
      x 1 * x 2 * cosine (u 1) (u 2)) ≤
      ∑ i : Fin 3, x i.castSucc ^ 2 := by
  have h := general_three_energy_le (fun i : Fin 3 => u i.castSucc)
    (fun i => hu i.castSucc) he (fun i : Fin 3 => x i.castSucc)
  rw [energy] at h
  simp only [Fin.sum_univ_three] at h ⊢
  norm_num at h
  rw [cosine_symm (u 1) (u 0), cosine_symm (u 2) (u 0),
    cosine_symm (u 2) (u 1)] at h
  change 2 * (x 0 * x 1 * cosine (u 0) (u 1) +
    x 0 * x 2 * cosine (u 0) (u 2) + x 1 * x 2 * cosine (u 1) (u 2)) ≤
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  nlinarith only [h]

theorem tetra_energy_le_of_enclosing_first_three (u : Config)
    (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing (fun i : Fin 3 => u i.castSucc))
    (x : Fin 4 → ℝ) (_hx : ∀ i, 0 ≤ x i) :
    energy u x ≤ ∑ i, x i ^ 2 := by
  let A : ℝ := ∑ i : Fin 3, x i.castSucc ^ 2
  let B : ℝ := ∑ i : Fin 3, x i.castSucc * cosine (u i.castSucc) (u 3)
  let C : ℝ := ∑ i : Fin 3, cosine (u i.castSucc) (u 3) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : C ≤ 2 := by
    have h := cosine_column_sq_le (fun i : Fin 3 => u i.castSucc)
      (fun i => hu i.castSucc) he (u 3) (hu 3)
    convert h using 1 <;> norm_num
  have hCS : B ^ 2 ≤ A * C :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => x i.castSucc) (fun i => cosine (u i.castSucc) (u 3))
  have hB : B ^ 2 ≤ 2 * A := by
    have hmul := mul_le_mul_of_nonneg_left hC hA
    nlinarith only [hCS, hmul]
  have hcross : 2 * x 3 * B ≤ A + 2 * x 3 ^ 2 := by
    nlinarith only [hB, sq_nonneg (B - 2 * x 3)]
  have htriangle := enclosing_first_three_quadratic u hu he x
  have htotal : (∑ i : Fin 4, x i ^ 2) = A + x 3 ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [energy_four_split, htotal]
  change _ + x 3 * B ≤ A + x 3 ^ 2
  change 2 * _ ≤ A at htriangle
  linarith

/-- A strict column estimate makes the boundary inequality strict for
positive coefficients. This isolates the geometric strictness argument
from the scalar block calculation. -/
theorem tetra_energy_lt_of_enclosing_first_three (u : Config)
    (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing (fun i : Fin 3 => u i.castSucc))
    (hcolumn : (∑ i : Fin 3, cosine (u i.castSucc) (u 3) ^ 2) < 2)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    energy u x < ∑ i, x i ^ 2 := by
  let A : ℝ := ∑ i : Fin 3, x i.castSucc ^ 2
  let B : ℝ := ∑ i : Fin 3, x i.castSucc * cosine (u i.castSucc) (u 3)
  let C : ℝ := ∑ i : Fin 3, cosine (u i.castSucc) (u 3) ^ 2
  have hA : 0 < A := by
    dsimp [A]
    exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hx i.castSucc)) Finset.univ_nonempty
  have hCS : B ^ 2 ≤ A * C :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => x i.castSucc) (fun i => cosine (u i.castSucc) (u 3))
  have hmul := mul_lt_mul_of_pos_left hcolumn hA
  have hB : B ^ 2 < 2 * A := by nlinarith only [hCS, hmul]
  have hcross : 2 * x 3 * B < A + 2 * x 3 ^ 2 := by
    nlinarith only [hB, sq_nonneg (B - 2 * x 3)]
  have htriangle := enclosing_first_three_quadratic u hu he x
  have htotal : (∑ i : Fin 4, x i ^ 2) = A + x 3 ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [energy_four_split, htotal]
  change _ + x 3 * B < A + x 3 ^ 2
  change 2 * _ ≤ A at htriangle
  linarith

end ShieldsKazarinoff.Angular
