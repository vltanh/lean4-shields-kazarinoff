import ShieldsKazarinoff.AngularBasic
import ShieldsKazarinoff.TransferTriangle

/-!
# The triangular boundary of the four-vector angular problem

The enclosed triple is handled by the exact weighted triangle identity.
The fourth column is controlled by finite Cauchy--Schwarz. All quantities
are actual half-angle kernels of vectors. Uncompiled source draft.
-/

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
  obtain ⟨a, ha, hs, hb⟩ := he
  have hs' : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three] using hs
  have hb' : a 0 • u 0 + a 1 • u 1 + a 2 • u 2 = 0 := by
    simpa [Fin.sum_univ_three] using hb
  have hdet := balanced_halfAngle_identity (u 0) (u 1) (u 2)
    (hu 0) (hu 1) (hu 2) (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)
    (by linarith) hb'
  have h := halfAngle_quadratic_nonneg
    (halfAngle (u 0) (u 1)) (halfAngle (u 0) (u 2)) (halfAngle (u 1) (u 2))
    (x 0) (x 1) (x 2)
    (halfAngle_nonneg _ _) (halfAngle_nonneg _ _) (halfAngle_nonneg _ _) hdet
  change 2 * (x 0 * x 1 * halfAngle (u 0) (u 1) +
      x 0 * x 2 * halfAngle (u 0) (u 2) +
      x 1 * x 2 * halfAngle (u 1) (u 2)) ≤ _
  simp only [Fin.sum_univ_three]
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
    simp only [A, Fin.sum_univ_four, Fin.sum_univ_three]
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
    simp only [A, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [energy_four_split, htotal]
  change _ + x 3 * B < A + x 3 ^ 2
  change 2 * _ ≤ A at htriangle
  linarith

end ShieldsKazarinoff.Angular
