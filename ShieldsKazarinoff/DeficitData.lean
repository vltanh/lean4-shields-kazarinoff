import ShieldsKazarinoff.Common

/-!
# Data and elementary identities for the deficit lemma

Uncompiled draft. Every hypothesis below is geometric data; no bound on the
deficit vector or quadratic box is included as a structure field.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

abbrev Triple := Fin 3 → ℝ

def triCoefficient (β : Triple) (i : Fin 3) : ℝ :=
  β (i + 1) / β (i + 2) + β (i + 2) / β (i + 1)

def triCap (β : Triple) (i : Fin 3) : ℝ := kappa - triCoefficient β i

def triGram (β : Triple) (i j : Fin 3) : ℝ :=
  if i = j then 1 else
    ((∑ k, β k ^ 2) - 2 * β i ^ 2 - 2 * β j ^ 2) /
      (2 * β i * β j)

def boxLambda (β : Triple) : ℝ := (∑ i, triCap β i) / Real.sqrt 2

def boxValue (β x : Triple) : ℝ :=
  (∑ i, ∑ j, x i * x j * triGram β i j) +
    boxLambda β * ∑ i, x i * (triCap β i - x i)

def InDeficitBox (β x : Triple) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ triCap β i

structure DeficitData where
  beta : Triple
  beta_pos : ∀ i, 0 < beta i
  v : Fin 3 → E3
  v_norm : ∀ i, ‖v i‖ = 1
  balance : ∑ i, beta i • v i = 0
  axis : E3
  axis_norm : ‖axis‖ = 1
  orthogonal : ∀ i, ⟪v i, axis⟫_ℝ = 0
  scale : Triple
  scale_pos : ∀ i, 0 < scale i
  scale_le_one : ∀ i, scale i ≤ 1
  vertical : Triple
  pythagoras : ∀ i, scale i ^ 2 + vertical i ^ 2 = 1

namespace DeficitData

def coefficient (d : DeficitData) (i : Fin 3) : ℝ := triCoefficient d.beta i
def cap (d : DeficitData) (i : Fin 3) : ℝ := max 0 (kappa - d.coefficient i)
def normal (d : DeficitData) (i : Fin 3) : E3 :=
  d.scale i • d.v i + d.vertical i • d.axis
def deficit (d : DeficitData) (i : Fin 3) : ℝ :=
  max 0 (kappa - d.coefficient i / d.scale i)
def repair (d : DeficitData) : E3 := ∑ i, d.deficit i • d.normal i
def horizontal (d : DeficitData) (i : Fin 3) : ℝ := d.deficit i * d.scale i
def height (d : DeficitData) (i : Fin 3) : ℝ := d.deficit i * d.vertical i
def capSum (d : DeficitData) : ℝ := ∑ i, d.cap i
def horizontalVector (d : DeficitData) : E3 := ∑ i, d.horizontal i • d.v i

lemma coefficient_ge_two (d : DeficitData) (i : Fin 3) :
    2 ≤ d.coefficient i := by
  have h₁ := d.beta_pos (i + 1)
  have h₂ := d.beta_pos (i + 2)
  dsimp [coefficient, triCoefficient]
  calc
    2 ≤ (d.beta (i + 1) ^ 2 + d.beta (i + 2) ^ 2) /
        (d.beta (i + 1) * d.beta (i + 2)) := by
      apply (le_div_iff₀ (mul_pos h₁ h₂)).2
      nlinarith [sq_nonneg (d.beta (i + 1) - d.beta (i + 2))]
    _ = _ := by
      field_simp [ne_of_gt h₁, ne_of_gt h₂]
      <;> ring

lemma deficit_nonneg (d : DeficitData) (i : Fin 3) : 0 ≤ d.deficit i :=
  le_max_left _ _

lemma cap_nonneg (d : DeficitData) (i : Fin 3) : 0 ≤ d.cap i :=
  le_max_left _ _

lemma normal_norm (d : DeficitData) (i : Fin 3) : ‖d.normal i‖ = 1 := by
  have hn : ‖d.normal i‖ ^ 2 = 1 := by
    rw [normal, norm_add_sq_real]
    simp only [norm_smul, d.v_norm, d.axis_norm, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, d.orthogonal, mul_zero, zero_mul, add_zero]
    exact d.pythagoras i
  nlinarith [norm_nonneg (d.normal i)]

lemma repair_decomposition (d : DeficitData) :
    d.repair = d.horizontalVector + (∑ i, d.height i) • d.axis := by
  simp only [repair, normal, smul_add, smul_smul, Finset.sum_add_distrib,
    horizontalVector, horizontal, height, Finset.sum_smul]

lemma horizontalVector_orthogonal (d : DeficitData) :
    ⟪d.horizontalVector, d.axis⟫_ℝ = 0 := by
  simp [horizontalVector, sum_inner, real_inner_smul_left, d.orthogonal]

lemma repair_norm_sq (d : DeficitData) :
    ‖d.repair‖ ^ 2 = ‖d.horizontalVector‖ ^ 2 + (∑ i, d.height i) ^ 2 := by
  rw [d.repair_decomposition, norm_add_sq_real]
  simp only [real_inner_smul_right, d.horizontalVector_orthogonal, mul_zero,
    zero_mul, norm_smul, d.axis_norm, mul_one, Real.norm_eq_abs, sq_abs,
    add_zero, zero_add]

end DeficitData
end ShieldsKazarinoff
