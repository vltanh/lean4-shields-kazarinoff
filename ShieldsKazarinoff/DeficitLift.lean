module

public import ShieldsKazarinoff.DeficitScalar

/-!
# Lifting the horizontal box to the three-dimensional deficit vector

These arguments include the signed vertical components.  Equality forces
each active component to be horizontal by the strict ellipse estimate;
the much longer classification of equality in the box is unnecessary here.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace DeficitData

lemma coefficient_le_div_scale (d : DeficitData) (i : Fin 3) :
    d.coefficient i ≤ d.coefficient i / d.scale i := by
  apply (le_div_iff₀ (d.scale_pos i)).2
  nlinarith [d.coefficient_ge_two i, d.scale_le_one i]

lemma deficit_le_cap (d : DeficitData) (i : Fin 3) :
    d.deficit i ≤ d.cap i := by
  apply max_le_max le_rfl
  linarith [d.coefficient_le_div_scale i]

lemma horizontal_nonneg (d : DeficitData) (i : Fin 3) :
    0 ≤ d.horizontal i :=
  mul_nonneg (d.deficit_nonneg i) (le_of_lt (d.scale_pos i))

lemma horizontal_le_cap (d : DeficitData) (i : Fin 3) :
    d.horizontal i ≤ d.cap i := by
  calc
    _ ≤ d.deficit i := by
      dsimp [horizontal]
      nlinarith [d.deficit_nonneg i, d.scale_le_one i]
    _ ≤ _ := d.deficit_le_cap i

lemma cap_pos_of_deficit_pos (d : DeficitData) {i : Fin 3}
    (hi : 0 < d.deficit i) : 0 < d.cap i :=
  lt_of_lt_of_le hi (d.deficit_le_cap i)

lemma active_deficit (d : DeficitData) {i : Fin 3}
    (hi : 0 < d.deficit i) :
    d.deficit i = kappa - d.coefficient i / d.scale i := by
  have hraw : 0 < kappa - d.coefficient i / d.scale i := by
    exact (lt_max_iff.mp hi).resolve_left (lt_irrefl 0)
  exact max_eq_right (le_of_lt hraw)

lemma active_cap (d : DeficitData) {i : Fin 3}
    (hi : 0 < d.deficit i) : d.cap i = kappa - d.coefficient i := by
  have hraw : 0 < kappa - d.coefficient i / d.scale i := by
    rw [d.active_deficit hi] at hi
    exact hi
  have hcap : 0 < kappa - d.coefficient i := by
    linarith [d.coefficient_le_div_scale i]
  exact max_eq_right (le_of_lt hcap)

lemma active_horizontal (d : DeficitData) {i : Fin 3}
    (hi : 0 < d.deficit i) :
    d.horizontal i = kappa * d.scale i - d.coefficient i := by
  rw [horizontal, d.active_deficit hi]
  field_simp [ne_of_gt (d.scale_pos i)]
  <;> ring

lemma active_ellipse_identity (d : DeficitData) {i : Fin 3}
    (hi : 0 < d.deficit i) :
    d.height i ^ 2 * (d.coefficient i + d.horizontal i) ^ 2 =
      d.horizontal i ^ 2 * (kappa - d.coefficient i - d.horizontal i) *
        (kappa + d.coefficient i + d.horizontal i) := by
  have hshift : d.coefficient i + d.horizontal i = kappa * d.scale i := by
    rw [d.active_horizontal hi]
    ring
  have hv : d.vertical i ^ 2 = 1 - d.scale i ^ 2 := by
    linarith [d.pythagoras i]
  calc
    _ = (d.deficit i ^ 2 * d.vertical i ^ 2) *
        (kappa * d.scale i) ^ 2 := by rw [hshift]; simp only [height, mul_pow]
    _ = kappa ^ 2 * (d.deficit i * d.scale i) ^ 2 *
        (1 - d.scale i ^ 2) := by rw [hv]; ring
    _ = d.horizontal i ^ 2 *
        (kappa - (d.coefficient i + d.horizontal i)) *
        (kappa + (d.coefficient i + d.horizontal i)) := by
      rw [hshift]
      dsimp [horizontal]
      ring
    _ = _ := by ring

lemma component_ellipse (d : DeficitData) (i : Fin 3) :
    d.height i ^ 2 ≤ (d.cap i / Real.sqrt 2) *
      d.horizontal i * (d.cap i - d.horizontal i) := by
  by_cases hi : 0 < d.deficit i
  · rw [d.active_cap hi]
    exact ellipse_bound (d.coefficient_ge_two i) (d.horizontal_nonneg i)
      (by simpa [d.active_cap hi] using d.horizontal_le_cap i)
      (d.active_ellipse_identity hi)
  · have hz : d.deficit i = 0 :=
      le_antisymm (le_of_not_gt hi) (d.deficit_nonneg i)
    simp [height, horizontal, hz]

lemma component_ellipse_strict (d : DeficitData) {i : Fin 3}
    (hi : 0 < d.deficit i) (hvertical : d.vertical i ≠ 0) :
    d.height i ^ 2 < (d.cap i / Real.sqrt 2) *
      d.horizontal i * (d.cap i - d.horizontal i) := by
  have hx : 0 < d.horizontal i := mul_pos hi (d.scale_pos i)
  have hs : d.scale i < 1 := by
    nlinarith [d.pythagoras i, sq_pos_of_ne_zero hvertical,
      d.scale_pos i, d.scale_le_one i]
  have hxa : d.horizontal i < kappa - d.coefficient i := by
    rw [d.active_horizontal hi]
    nlinarith [kappa_pos]
  rw [d.active_cap hi]
  exact ellipse_bound_strict (d.coefficient_ge_two i) hx hxa
    (d.active_ellipse_identity hi)

def liftedValue (d : DeficitData) : ℝ :=
  ‖d.horizontalVector‖ ^ 2 + (d.capSum / Real.sqrt 2) *
    ∑ i, d.horizontal i * (d.cap i - d.horizontal i)

lemma variance_nonneg (d : DeficitData) (i : Fin 3) :
    0 ≤ d.horizontal i * (d.cap i - d.horizontal i) :=
  mul_nonneg (d.horizontal_nonneg i) (sub_nonneg.mpr (d.horizontal_le_cap i))

theorem vertical_sum_sq_le (d : DeficitData) :
    (∑ i, d.height i) ^ 2 ≤ (d.capSum / Real.sqrt 2) *
      ∑ i, d.horizontal i * (d.cap i - d.horizontal i) := by
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin 3))
    (r := d.height) (f := d.cap)
    (g := fun i => d.horizontal i * (d.cap i - d.horizontal i) / Real.sqrt 2)
    (fun i _ => d.cap_nonneg i)
    (fun i _ => div_nonneg (d.variance_nonneg i) (le_of_lt sqrt_two_pos))
    (fun i _ => by convert d.component_ellipse i using 1 <;> ring)
  calc
    _ ≤ (∑ i, d.cap i) *
        ∑ i, d.horizontal i * (d.cap i - d.horizontal i) / Real.sqrt 2 := hCS
    _ = _ := by rw [← Finset.sum_div]; dsimp [capSum]; ring

theorem norm_sq_le_liftedValue (d : DeficitData) :
    ‖d.repair‖ ^ 2 ≤ d.liftedValue := by
  rw [d.repair_norm_sq]
  exact add_le_add_right d.vertical_sum_sq_le _

/-- Strict lifting for an active tilted component.  All cap positivity is
only used to divide by the cap in Cauchy's inequality. -/
theorem norm_sq_lt_liftedValue (d : DeficitData)
    (hcap : ∀ i, 0 < d.cap i) {j : Fin 3}
    (hj : 0 < d.deficit j) (hv : d.vertical j ≠ 0) :
    ‖d.repair‖ ^ 2 < d.liftedValue := by
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin 3)) (r := d.height) (f := d.cap)
    (g := fun i => d.height i ^ 2 / d.cap i)
    (fun i _ => le_of_lt (hcap i))
    (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hcap i)))
    (fun i _ => by
      have he : d.cap i * (d.height i ^ 2 / d.cap i) = d.height i ^ 2 := by
        field_simp [ne_of_gt (hcap i)]
      exact le_of_eq he.symm)
  have hle (i : Fin 3) : d.height i ^ 2 / d.cap i ≤
      d.horizontal i * (d.cap i - d.horizontal i) / Real.sqrt 2 := by
    apply (div_le_iff₀ (hcap i)).2
    convert d.component_ellipse i using 1 <;> ring
  have hlt : d.height j ^ 2 / d.cap j <
      d.horizontal j * (d.cap j - d.horizontal j) / Real.sqrt 2 := by
    apply (div_lt_iff₀ (hcap j)).2
    convert d.component_ellipse_strict hj hv using 1 <;> ring
  have hsum : (∑ i, d.height i ^ 2 / d.cap i) <
      ∑ i, d.horizontal i * (d.cap i - d.horizontal i) / Real.sqrt 2 := by
    exact Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
  have hA : 0 < ∑ i, d.cap i :=
    Finset.sum_pos (fun i _ => hcap i) Finset.univ_nonempty
  have hvertical : (∑ i, d.height i) ^ 2 <
      (d.capSum / Real.sqrt 2) *
        ∑ i, d.horizontal i * (d.cap i - d.horizontal i) := by
    calc
      _ ≤ (∑ i, d.cap i) * ∑ i, d.height i ^ 2 / d.cap i := hCS
      _ < (∑ i, d.cap i) *
          ∑ i, d.horizontal i * (d.cap i - d.horizontal i) / Real.sqrt 2 :=
        mul_lt_mul_of_pos_left hsum hA
      _ = _ := by rw [← Finset.sum_div]; dsimp [capSum]; ring
  rw [d.repair_norm_sq]
  exact add_lt_add_right hvertical _

end DeficitData
end ShieldsKazarinoff
