import ShieldsKazarinoff.AngularBasic
import ShieldsKazarinoff.TransferStationary
import ShieldsKazarinoff.FiniteGeometry

/-!
# Feasible common translations of enclosing unit directions

The normalization is explicit. A linear representation of the translation
direction gives rational barycentric coefficients after normalization.
The four-direction wrapper constructs that representation from the actual
tetrahedron's affine coordinates. Uncompiled source draft.
-/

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
  have hm : (∑ i, a i - t * α i) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hα]
    ring
  calc
    _ = (∑ i, a i • u i) - t • (∑ i, α i • u i) +
        (∑ i, a i - t * α i) • (t • v) := by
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
    haveI : IsEmpty (Fin N) := not_nonempty_iff.mp h
    have hz : (∑ i, a i) = 0 := by simp
    linarith
  letI : Nonempty (Fin N) := hne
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

/-- The common translation remains enclosing and unit on a two-sided
neighborhood; no differentiability or spectral conclusion is assumed. -/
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
      simpa using (show Continuous (fun t : ℝ => a i - t * α i) by fun_prop).continuousAt.tendsto
    exact Filter.Tendsto.eventually_const_lt (ha i) ht
  have hn : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖u i + t • v‖ := by
    intro i
    have ht : Filter.Tendsto (fun t : ℝ => ‖u i + t • v‖) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa [hu i] using
        (show Continuous (fun t : ℝ => ‖u i + t • v‖) by fun_prop).continuousAt.tendsto
    exact Filter.Tendsto.eventually_const_lt (by norm_num) ht
  filter_upwards [Filter.eventually_all.mpr hp, Filter.eventually_all.mpr hn] with t ht hnt
  exact ⟨fun i => normalizedShift_norm u v t i (hnt i),
    normalizedShift_enclosing u v a α has hbal hα hαv t ht hnt⟩

theorem tetra_normalizedShift_eventually_feasible (u : Config)
    (hu : Nondegenerate u) (hunit : ∀ i, ‖u i‖ = 1)
    (a : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (has : (∑ i, a i) = 1)
    (hbal : (∑ i, a i • u i) = 0) (v : E3) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ i, ‖normalizedShift u v t i‖ = 1) ∧ Enclosing (normalizedShift u v t) := by
  exact normalizedShift_eventually_feasible u hunit v a
    (variationCoefficients u hu v) ha has hbal
    (variationCoefficients_sum u hu v) (variationCoefficients_combination u hu v)

def tetraUnitEnclosingSet : Set Config :=
  {u | (∀ i, ‖u i‖ = 1) ∧ Enclosing u}

lemma tetra_enclosing_iff (u : Config) : Enclosing u ↔ (0 : E3) ∈ carrier u := by
  constructor
  · rintro ⟨a, ha, hs, hb⟩
    have h := mem_carrier_of_barycentric u a ha hs
    rwa [hb] at h
  · intro h
    obtain ⟨a, ha, hs, hb⟩ := carrier_barycentric h
    exact ⟨a, ha, hs, hb⟩

theorem isCompact_tetraUnitEnclosingSet : IsCompact tetraUnitEnclosingSet := by
  have hc : IsClosed {u : Config | Enclosing u} := by
    have heq : {u : Config | Enclosing u} =
        {u : Config | Metric.infDist 0 (carrier u) = 0} := by
      ext u
      rw [Set.mem_setOf_eq, tetra_enclosing_iff]
      exact (isCompact_carrier u).isClosed.mem_iff_infDist_zero
        ⟨u 0, vertex_mem_carrier u 0⟩
    rw [heq]
    exact isClosed_eq (continuous_carrier_infDist 0) continuous_const
  have hu : IsClosed {u : Config | ∀ i, ‖u i‖ = 1} := by
    have heq : {u : Config | ∀ i, ‖u i‖ = 1} =
        ⋂ i : Fin 4, {u : Config | ‖u i‖ = 1} := by ext u; simp
    rw [heq]
    exact isClosed_iInter (fun i => isClosed_eq (by fun_prop) continuous_const)
  have hclosed : IsClosed tetraUnitEnclosingSet := hu.inter hc
  apply (isCompact_closedBall (0 : Config) 1).of_isClosed_subset hclosed
  intro u hu
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  simp only [dist_zero_right, Pi.zero_apply, hu.1 i, le_refl]

end ShieldsKazarinoff.Angular
