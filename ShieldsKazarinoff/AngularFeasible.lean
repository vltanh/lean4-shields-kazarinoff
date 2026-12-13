module

public import ShieldsKazarinoff.AngularBasic

/-!
# Feasible common translations of enclosing unit directions

A linear representation of the translation direction supplies positive
barycentric coefficients for the normalized family near the original family.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

variable {N : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def normalizedShift (u : Fin N → E) (v : E) (t : ℝ) (i : Fin N) : E :=
  ‖u i + t • v‖⁻¹ • (u i + t • v)

lemma normalizedShift_zero (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1) (v : E) :
    normalizedShift u v 0 = u := by
  funext i
  simp [normalizedShift, hu]

lemma normalizedShift_norm (u : Fin N → E) (v : E) (t : ℝ) (i : Fin N)
    (h : 0 < ‖u i + t • v‖) : ‖normalizedShift u v t i‖ = 1 := by
  rw [normalizedShift, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  exact inv_mul_cancel₀ (ne_of_gt h)

lemma common_shift_balance (u : Fin N → E) (v : E) (a α : Fin N → ℝ)
    (ha : (∑ i, a i) = 1) (hbal : (∑ i, a i • u i) = 0)
    (hα : (∑ i, α i) = 0) (hαv : (∑ i, α i • u i) = v) (t : ℝ) :
    (∑ i, (a i - t * α i) • (u i + t • v)) = 0 := by
  have hm : (∑ i, (a i - t * α i)) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hα]
    ring
  calc
    _ = (∑ i, a i • u i) - t • (∑ i, α i • u i) +
        (∑ i, (a i - t * α i)) • (t • v) := by
      simp only [smul_add, sub_smul, mul_smul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_smul]
    _ = 0 := by rw [hbal, hαv, hm]; module

lemma normalizedShift_enclosing (u : Fin N → E) (v : E) (a α : Fin N → ℝ)
    (ha : (∑ i, a i) = 1) (hbal : (∑ i, a i • u i) = 0)
    (hα : (∑ i, α i) = 0) (hαv : (∑ i, α i • u i) = v)
    (t : ℝ) (hpos : ∀ i, 0 < a i - t * α i)
    (hnorm : ∀ i, 0 < ‖u i + t • v‖) : Enclosing (normalizedShift u v t) := by
  classical
  let b : Fin N → ℝ := fun i => (a i - t * α i) * ‖u i + t • v‖
  let B : ℝ := ∑ i, b i
  have hne : Nonempty (Fin N) := by
    by_contra h
    have : IsEmpty (Fin N) := not_nonempty_iff.mp h
    have hz : (∑ i, a i) = 0 := by simp
    linarith
  let : Nonempty (Fin N) := hne
  have hb : ∀ i, 0 < b i := fun i => mul_pos (hpos i) (hnorm i)
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hterm (i : Fin N) : b i • normalizedShift u v t i =
      (a i - t * α i) • (u i + t • v) := by
    dsimp [b, normalizedShift]
    rw [smul_smul]
    congr 1
    field_simp [ne_of_gt (hnorm i)]
  have hzero : (∑ i, b i • normalizedShift u v t i) = 0 := by
    simp only [hterm]
    exact common_shift_balance u v a α ha hbal hα hαv t
  refine ⟨fun i => b i / B, (fun i => div_nonneg (hb i).le hB.le), ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt hB)
  · simp only [div_eq_mul_inv, mul_comm _ B⁻¹, mul_smul,
      ← Finset.smul_sum, hzero, smul_zero]

/-- The normalized common translation is enclosing and unit near zero. -/
theorem normalizedShift_eventually_feasible (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (v : E) (a α : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (has : (∑ i, a i) = 1)
    (hbal : (∑ i, a i • u i) = 0)
    (hα : (∑ i, α i) = 0) (hαv : (∑ i, α i • u i) = v) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ i, ‖normalizedShift u v t i‖ = 1) ∧ Enclosing (normalizedShift u v t) := by
  have hp : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a i - t * α i := by
    intro i
    have ht : Filter.Tendsto (fun t : ℝ => a i - t * α i) (𝓝 0) (𝓝 (a i)) := by
      simpa using (show Continuous (fun t : ℝ => a i - t * α i) by fun_prop).continuousAt (x := (0 : ℝ)) |>.tendsto
    exact Filter.Tendsto.eventually_const_lt (ha i) ht
  have hn : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖u i + t • v‖ := by
    intro i
    have ht : Filter.Tendsto (fun t : ℝ => ‖u i + t • v‖) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa [hu i] using
        (show Continuous (fun t : ℝ => ‖u i + t • v‖) by fun_prop).continuousAt (x := (0 : ℝ)) |>.tendsto
    exact Filter.Tendsto.eventually_const_lt (by norm_num) ht
  filter_upwards [Filter.eventually_all.mpr hp, Filter.eventually_all.mpr hn] with t ht hnt
  exact ⟨fun i => normalizedShift_norm u v t i (hnt i),
    normalizedShift_enclosing u v a α has hbal hα hαv t ht hnt⟩

end ShieldsKazarinoff.Angular
