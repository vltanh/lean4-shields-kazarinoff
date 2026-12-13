import ShieldsKazarinoff.AngularGeneralVariation

/-! # The enclosing angular inequality in every finite dimension

Uncompiled source draft. No compiler, build, tests or CI were run.
The proof uses compactness, an explicit positive Hessian trace, and
induction through an enclosing face obtained by deleting one index.
-/

noncomputable section
open Set Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive weights: the weak inequality follows by cardinality induction
and maximization over actual enclosing unit configurations. -/
theorem general_energy_le_pos [FiniteDimensional ℝ E] :
    ∀ {N : ℕ}, 2 ≤ N → ∀ (u : Fin N → E), (∀ i, ‖u i‖ = 1) →
      Enclosing u → ∀ (x : Fin N → ℝ), (∀ i, 0 < x i) →
      energy u x ≤ ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN u hu he x hx
    by_cases h2 : N = 2
    · subst N
      simpa only [Nat.cast_ofNat, sub_self, zero_div, zero_mul] using
        general_two_energy_le u hu he x
    by_cases h3 : N = 3
    · subst N
      convert general_three_energy_le u hu he x using 1 <;> norm_num
    have h4 : 4 ≤ N := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨w, hw, hm⟩ := (isCompact_unitEnclosingSet (N := n + 1) (E := E)).exists_isMaxOn
      ⟨u, hu, he⟩ (energy_continuous x).continuousOn
    have ho := general_maximum_has_enclosing_omission h4 w hw x hx hm
    obtain ⟨e, he'⟩ := enclosing_prefix_of_omission w ho
    have hind := ih n (by omega) (by omega)
      (fun i : Fin n => w (e i.castSucc)) (fun i => hw.1 (e i.castSucc))
      he' (fun i => x (e i.castSucc)) (fun i => hx (e i.castSucc))
    have hb := general_energy_le_of_enclosing_prefix (by omega : 2 ≤ n)
      (w ∘ e) (fun i => hw.1 (e i)) he' (x ∘ e) hind
    have hwbound : energy w x ≤ (((n + 1 : ℕ) : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
      simpa only [energy_reindex, Function.comp_apply, sum_squares_reindex] using hb
    exact ((isMaxOn_iff.mp hm) u ⟨hu, he⟩).trans hwbound

/-- The angular spectral inequality for an arbitrary finite enclosing unit
family, including zero weights and collapsed configurations. -/
theorem general_energy_le [FiniteDimensional ℝ E] {N : ℕ}
    (hN : 2 ≤ N) (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    energy u x ≤ ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  let f : ℝ → ℝ := fun t => energy u (fun i => x i + t) -
    ((N : ℝ) - 2) / 2 * ∑ i, (x i + t) ^ 2
  have hf : Continuous f := by
    dsimp [f]
    exact ((energy_weights_continuous u).comp (by fun_prop)).sub (by fun_prop)
  have ht : Tendsto f (𝓝[>] (0 : ℝ))
      (𝓝 (energy u x - ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2)) := by
    simpa [f] using hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonpos.mpr (general_energy_le_pos hN u hu he (fun i => x i + t)
      (fun i => add_pos_of_nonneg_of_pos (hx i) ht))
  exact sub_nonpos.mp (le_of_tendsto ht hle)

theorem general_energy_lt_pos [FiniteDimensional ℝ E] {N : ℕ}
    (hN : 4 ≤ N) (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin N → ℝ) (hx : ∀ i, 0 < x i)
    (hd : Pairwise (fun i j => u i ≠ u j)) :
    energy u x < ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hle := general_energy_le_pos (by omega : 2 ≤ n + 1) u hu he x hx
  by_contra hlt
  have heq : energy u x = (((n + 1 : ℕ) : ℝ) - 2) / 2 * ∑ i, x i ^ 2 :=
    le_antisymm hle (le_of_not_gt hlt)
  have hm : IsMaxOn (fun w => energy w x) (unitEnclosingSet (n + 1) E) u := by
    rw [isMaxOn_iff]
    intro w hw
    rw [heq]
    exact general_energy_le_pos (by omega) w hw.1 hw.2 x hx
  obtain ⟨e, he'⟩ := enclosing_prefix_of_omission u
    (general_maximum_has_enclosing_omission hN u ⟨hu, he⟩ x hx hm)
  have hd' : Pairwise (fun i j => (u ∘ e) i ≠ (u ∘ e) j) := by
    intro i j hij h
    exact hd (fun heq => hij (e.injective heq)) h
  have hind := general_energy_le_pos (by omega : 2 ≤ n)
    (fun i : Fin n => u (e i.castSucc)) (fun i => hu (e i.castSucc))
    he' (fun i => x (e i.castSucc)) (fun i => hx (e i.castSucc))
  have hb := general_energy_lt_of_enclosing_prefix (by omega : 3 ≤ n)
    (u ∘ e) (fun i => hu (e i)) he' hd' (x ∘ e) (fun i => hx (e i)) hind
  have hstrict : energy u x < (((n + 1 : ℕ) : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
    simpa only [energy_reindex, Function.comp_apply, sum_squares_reindex] using hb
  exact (ne_of_lt hstrict) heq

/-- On a pairwise distinct unit family, the complete-graph bound is
strict for every nonnegative nonzero vector. No enclosure is needed. -/
lemma uniform_energy_lt {N : ℕ} (hN : 3 ≤ N) (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hd : Pairwise (fun i j => u i ≠ u j)) (hxpos : ∃ i, 0 < x i) :
    energy u x < ((N : ℝ) - 1) / 2 * ∑ i, x i ^ 2 := by
  have hpair (i j : Fin N) (_hij : i ≠ j) :
      x i * x j * cosine (u i) (u j) ≤ (x i ^ 2 + x j ^ 2) / 2 := by
    have hm := mul_le_mul_of_nonneg_left (cosine_le_one (u i) (u j) (hu i) (hu j))
      (mul_nonneg (hx i) (hx j))
    nlinarith only [hm, sq_nonneg (x i - x j)]
  obtain ⟨i, hi⟩ := hxpos
  obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
  have hij := Ne.symm hji
  have hp : x i * x j * cosine (u i) (u j) < (x i ^ 2 + x j ^ 2) / 2 := by
    by_cases hj : 0 < x j
    · have hm := mul_lt_mul_of_pos_left
        (cosine_lt_one (u i) (u j) (hu i) (hu j) (hd hij)) (mul_pos hi hj)
      nlinarith only [hm, sq_nonneg (x i - x j)]
    · have hj0 : x j = 0 := le_antisymm (le_of_not_gt hj) (hx j)
      rw [hj0]
      nlinarith only [sq_pos_of_pos hi]
  have hh := FiniteGeometry.pairSum_lt hpair i j hij hp
  rw [FiniteGeometry.pairSum_endpoint_average] at hh
  simpa only [FiniteGeometry.pairSum, energy, Fintype.card_fin] using hh

/-- Strictness for all nonnegative nonzero weights. A zero coefficient
is deleted, after which the elementary complete-graph bound is strict. -/
theorem general_energy_lt [FiniteDimensional ℝ E] {N : ℕ}
    (hN : 4 ≤ N) (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hd : Pairwise (fun i j => u i ≠ u j)) (hxpos : ∃ i, 0 < x i) :
    energy u x < ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  classical
  by_cases hpos : ∀ i, 0 < x i
  · exact general_energy_lt_pos hN u hu he x hpos hd
  push_neg at hpos
  obtain ⟨k, hk⟩ := hpos
  have hxk : x k = 0 := le_antisymm hk (hx k)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) k
  have helast : e (Fin.last n) = k := by simp [e]
  let v : Fin n → E := fun i => u (e i.castSucc)
  let y : Fin n → ℝ := fun i => x (e i.castSucc)
  have hy : ∀ i, 0 ≤ y i := fun i => hx _
  have hsum : (∑ i : Fin (n + 1), x i ^ 2) = ∑ i : Fin n, y i ^ 2 := by
    have hh := sum_squares_reindex x e
    simpa only [Fin.sum_univ_castSucc, helast, hxk, zero_pow (by decide : 2 ≠ 0),
      add_zero] using hh.symm
  have hspos : 0 < ∑ i : Fin n, y i ^ 2 := by
    rw [← hsum]
    obtain ⟨i, hi⟩ := hxpos
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_pos hi⟩
  have hypos : ∃ i, 0 < y i := by
    by_contra hh
    push_neg at hh
    have hz : ∀ i, y i = 0 := fun i => le_antisymm (hh i) (hy i)
    simp only [hz, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hspos
    exact (lt_irrefl 0) hspos
  have hdv : Pairwise (fun i j => v i ≠ v j) := by
    intro i j hij hh
    apply hd (fun heq => hij (Fin.ext (congrArg Fin.val (e.injective heq)))) hh
  have hh := uniform_energy_lt (by omega : 3 ≤ n) v (fun i => hu _) y hy hdv hypos
  have henergy : energy u x = energy v y := by
    rw [← energy_reindex u x e, energy_prefix_split]
    simp only [Function.comp_apply, helast, hxk, zero_mul, add_zero]
  rw [henergy, hsum]
  convert hh using 1 <;> push_cast <;> ring

/-- Absolute values extend the weak quadratic-form statement to all real
weights, with the same sharp coefficient. -/
theorem general_energy_le_real [FiniteDimensional ℝ E] {N : ℕ}
    (hN : 2 ≤ N) (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin N → ℝ) :
    energy u x ≤ ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  have hh := general_energy_le hN u hu he (fun i => |x i|) (fun i => abs_nonneg _)
  simpa only [sq_abs] using (energy_abs_le u x).trans hh

/-- Distinct enclosing directions give the strict quadratic-form bound
for every nonzero real vector as well. -/
theorem general_energy_lt_real [FiniteDimensional ℝ E] {N : ℕ}
    (hN : 4 ≤ N) (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1)
    (he : Enclosing u) (x : Fin N → ℝ)
    (hd : Pairwise (fun i j => u i ≠ u j)) (hxne : ∃ i, x i ≠ 0) :
    energy u x < ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 := by
  have hxpos : ∃ i, 0 < |x i| := by
    obtain ⟨i, hi⟩ := hxne
    exact ⟨i, abs_pos.mpr hi⟩
  have hh := general_energy_lt hN u hu he (fun i => |x i|) (fun i => abs_nonneg _)
    hd hxpos
  simpa only [sq_abs] using lt_of_le_of_lt (energy_abs_le u x) hh

end ShieldsKazarinoff.Angular
