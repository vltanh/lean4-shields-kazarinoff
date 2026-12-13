import ShieldsKazarinoff.Angular
import ShieldsKazarinoff.FinitePairs
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Finite-dimensional angular maximization: geometric preliminaries

Uncompiled source draft. All enclosing relations are actual barycentric
relations. The compact maximum, affine-dependence reduction and feasible
variation coordinates are proved here, without certificate hypotheses.
-/

noncomputable section
open Set Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

variable {N : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unitEnclosingSet (N : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (Fin N → E) :=
  {u | (∀ i, ‖u i‖ = 1) ∧ Enclosing u}

/-- An omitted index is recorded by a zero coefficient in an actual
nonnegative barycentric relation. -/
def EnclosingOmission (u : Fin N → E) : Prop :=
  ∃ (a : Fin N → ℝ) (i : Fin N),
    (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j • u j) = 0 ∧ a i = 0

lemma enclosing_reindex_general (u : Fin N → E) (he : Enclosing u)
    (e : Equiv.Perm (Fin N)) : Enclosing (u ∘ e) := by
  obtain ⟨a, ha, hs, hb⟩ := he
  refine ⟨a ∘ e, (fun i => ha (e i)), ?_, ?_⟩
  · exact (Equiv.sum_comp e a).trans hs
  · exact (Equiv.sum_comp e (fun i => a i • u i)).trans hb

lemma enclosing_prefix_of_omission {n : ℕ} (u : Fin (n + 1) → E)
    (ho : EnclosingOmission u) :
    ∃ e : Equiv.Perm (Fin (n + 1)), Enclosing (fun j : Fin n => u (e j.castSucc)) := by
  classical
  obtain ⟨a, i, ha, hs, hb, hi⟩ := ho
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i
  have he : e (Fin.last n) = i := by simp [e]
  refine ⟨e, fun j => a (e j.castSucc), (fun j => ha _), ?_, ?_⟩
  · have h := (Equiv.sum_comp e a).trans hs
    simpa only [Fin.sum_univ_castSucc, he, hi, add_zero] using h
  · have h := (Equiv.sum_comp e (fun j => a j • u j)).trans hb
    simpa only [Fin.sum_univ_castSucc, he, hi, zero_smul, add_zero] using h

lemma affineIndependent_iff_zero_relation (u : Fin N → E) :
    AffineIndependent ℝ u ↔ ∀ d : Fin N → ℝ,
      (∑ i, d i) = 0 → (∑ i, d i • u i) = 0 → ∀ i, d i = 0 := by
  rw [affineIndependent_iff_of_fintype]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hs
  simp only [Finset.weightedVSub_eq_linear_combination _ hs]

lemma affine_balancing_unique (u : Fin N → E) (hi : AffineIndependent ℝ u)
    (a b : Fin N → ℝ) (ha : (∑ i, a i) = 1) (hb : (∑ i, b i) = 1)
    (ha0 : (∑ i, a i • u i) = 0) (hb0 : (∑ i, b i • u i) = 0) : a = b := by
  have hsum : (∑ i, a i - b i) = 0 := by
    rw [Finset.sum_sub_distrib, ha, hb, sub_self]
  have hrel : (∑ i, (a i - b i) • u i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ha0, hb0, sub_self]
  have h := (affineIndependent_iff_zero_relation u).mp hi _ hsum hrel
  funext i
  exact sub_eq_zero.mp (h i)

lemma enclosing_omission_of_affine_dependent (u : Fin N → E)
    (he : Enclosing u) (hi : ¬ AffineIndependent ℝ u) : EnclosingOmission u := by
  classical
  obtain ⟨a, ha, has, hau⟩ := he
  rw [affineIndependent_iff_zero_relation] at hi
  push_neg at hi
  obtain ⟨d, hds, hdu, k, hdk⟩ := hi
  obtain ⟨i₀, _, hi₀⟩ := exists_pos_of_sum_zero_of_exists_nonzero d hds
    ⟨k, Finset.mem_univ k, hdk⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < d i)
  have hS : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => a j / d j) hS
  have hdi : 0 < d i := (Finset.mem_filter.mp hi).2
  let q : Fin N → ℝ := fun j => a j - a i / d i * d j
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    by_cases hdj : 0 < d j
    · exact sub_nonneg.mpr ((le_div_iff₀ hdj).mp (hmin j (by simp [S, hdj])))
    · have hp : a i / d i * d j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha i) hdi.le) (le_of_not_gt hdj)
      linarith [ha j]
  refine ⟨q, i, hq, ?_, ?_, ?_⟩
  · simp only [q, Finset.sum_sub_distrib, ← Finset.mul_sum, has, hds, mul_zero, sub_zero]
  · simp only [q, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hau, hdu, smul_zero, sub_zero]
  · simp [q, ne_of_gt hdi]

/-- Compactness is obtained by projecting the compact space of unit
configurations together with their simplex of balancing coefficients. -/
theorem isCompact_unitEnclosingSet [FiniteDimensional ℝ E] :
    IsCompact (unitEnclosingSet N E) := by
  let U : Set (Fin N → E) := {u | ∀ i, ‖u i‖ = 1}
  have hUclosed : IsClosed U := by
    have hU : U = ⋂ i : Fin N, {u : Fin N → E | ‖u i‖ = 1} := by
      ext u
      simp [U]
    rw [hU]
    exact isClosed_iInter (fun i => isClosed_eq (by fun_prop) continuous_const)
  have hUcompact : IsCompact U := by
    apply (isCompact_closedBall (0 : Fin N → E) 1).of_isClosed_subset hUclosed
    intro u hu
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    simp only [dist_zero_right, Pi.zero_apply, hu i, le_refl]
  let K : Set ((Fin N → E) × (Fin N → ℝ)) :=
    (U ×ˢ stdSimplex ℝ (Fin N)) ∩ {z | (∑ i, z.2 i • z.1 i) = 0}
  have hK : IsCompact K :=
    (hUcompact.prod (isCompact_stdSimplex ℝ (Fin N))).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have heq : Prod.fst '' K = unitEnclosingSet N E := by
    ext u
    constructor
    · rintro ⟨⟨v, a⟩, ⟨⟨hv, ha, hs⟩, hb⟩, rfl⟩
      exact ⟨hv, a, ha, hs, hb⟩
    · rintro ⟨hu, a, ha, hs, hb⟩
      exact ⟨(u, a), ⟨⟨hu, ha, hs⟩, hb⟩, rfl⟩
  rw [← heq]
  exact hK.image continuous_fst

/-- Every direction in the linear span has a representation whose
coefficients sum to zero, using the given balancing relation. -/
lemma span_variation_coordinates (u : Fin N → E) (a : Fin N → ℝ)
    (has : (∑ i, a i) = 1) (hau : (∑ i, a i • u i) = 0)
    (v : Submodule.span ℝ (Set.range u)) :
    ∃ α : Fin N → ℝ, (∑ i, α i) = 0 ∧ (∑ i, α i • u i) = (v : E) := by
  obtain ⟨b, hb⟩ := Submodule.mem_span_range_iff_exists_fun.mp v.property
  refine ⟨fun i => b i - (∑ j, b j) * a i, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, has, mul_one, sub_self]
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hb, hau, smul_zero, sub_zero]

lemma vectorSpan_le_linearSpan (u : Fin N → E) :
    vectorSpan ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range u) := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro v ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    (Submodule.subset_span ⟨j, rfl⟩)

lemma three_le_finrank_span [FiniteDimensional ℝ E] (hN : 4 ≤ N)
    (u : Fin N → E) (hi : AffineIndependent ℝ u) :
    3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range u)) = N - 1 :=
    hi.finrank_vectorSpan (by simp only [Fintype.card_fin]; omega)
  have hm := Submodule.finrank_mono (vectorSpan_le_linearSpan u)
  rw [hdim] at hm
  omega

end ShieldsKazarinoff.Angular
