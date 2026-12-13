import ShieldsKazarinoff.AngularGeneralBoundary

/-! # The angular maximum principle in every finite dimension

Uncompiled source draft. The Hessian trace is taken in the actual linear
span of the directions. This treats ambient spaces of every dimension,
without assuming that the ambient dimension equals the simplex dimension.
-/

noncomputable section
open Set Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace ShieldsKazarinoff.Angular

variable {N : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma general_interior_cosine_pos (hN : 4 ≤ N) (u : Fin N → E)
    (hu : ∀ i, ‖u i‖ = 1) (hi : AffineIndependent ℝ u)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (has : (∑ i, a i) = 1) (hau : (∑ i, a i • u i) = 0) :
    ∀ i j, i ≠ j → 0 < cosine (u i) (u j) := by
  classical
  intro i j hij
  by_contra hpos
  have hc : cosine (u i) (u j) = 0 :=
    le_antisymm (le_of_not_gt hpos) (cosine_nonneg _ _)
  have hsum : u i + u j = 0 := by
    have hh := cosine_eq_half_norm (u i) (u j) (hu i) (hu j)
    exact norm_eq_zero.mp (by linarith)
  let b : Fin N → ℝ := fun k =>
    (if k = i then (1 / 2 : ℝ) else 0) + (if k = j then (1 / 2 : ℝ) else 0)
  have hbs : (∑ k, b k) = 1 := by simp [b, Finset.sum_add_distrib]
  have hbu : (∑ k, b k • u k) = 0 := by
    simp only [b, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← smul_add, hsum, smul_zero]
  have hab := affine_balancing_unique u hi a b has hbs hau hbu
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  have hak : a k = 0 := by rw [hab]; simp [b, hki, hkj]
  exact (ne_of_gt (ha k)) hak

theorem general_shiftEnergySecond_trace_pos {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (hdim : 3 ≤ Fintype.card ι) (hN : 2 ≤ N)
    (u : Fin N → E) (x : Fin N → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hx : ∀ i, 0 < x i)
    (hd : Pairwise (fun i j => u i ≠ u j))
    (hc : ∀ i j, i ≠ j → 0 < cosine (u i) (u j)) :
    0 < ∑ l, shiftEnergySecond u x (b l) := by
  classical
  let T : Fin N → Fin N → ℝ := fun i j =>
    (1 - ⟪u i, u j⟫_ℝ) *
      (2 * (Fintype.card ι : ℝ) - 5 - ⟪u i, u j⟫_ℝ) /
        (4 * cosine (u i) (u j))
  have htrace : (∑ l, shiftEnergySecond u x (b l)) =
      (∑ i, ∑ j, if i ≠ j then x i * x j * T i j else 0) / 2 := by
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
      rw [shiftCosineSecond_trace b (u i) (u j) (hu i) (hu j) (hc i j hij)]
  have hp (i j : Fin N) (hij : i ≠ j) : 0 < x i * x j * T i j := by
    have hs := unit_inner_lt_one (u i) (u j) (hu i) (hu j) (hd hij)
    have hdR : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hdim
    exact mul_pos (mul_pos (hx i) (hx j))
      (div_pos (mul_pos (by linarith) (by linarith))
        (mul_pos (by norm_num) (hc i j hij)))
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro hh
    have hv := congrArg Fin.val hh
    simp [i₀, i₁] at hv
  rw [htrace]
  apply div_pos _ (by norm_num)
  apply Finset.sum_pos' _ ⟨i₀, Finset.mem_univ _, ?_⟩
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs with hij
    · exact (hp i j hij).le
    · exact le_rfl
  · apply Finset.sum_pos' _ ⟨i₁, Finset.mem_univ _, ?_⟩
    · intro j _
      split_ifs with hij
      · exact (hp i₀ j hij).le
      · exact le_rfl
    · simpa only [if_pos h01] using hp i₀ i₁ h01

theorem general_no_interior_energy_maximum [FiniteDimensional ℝ E]
    (hN : 4 ≤ N) (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1)
    (hi : AffineIndependent ℝ u) (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (has : (∑ i, a i) = 1) (hau : (∑ i, a i • u i) = 0)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i)
    (hmax : IsMaxOn (fun w => energy w x) (unitEnclosingSet N E) u) : False := by
  let F : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  let v : Fin N → F := fun i => ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  let b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F := stdOrthonormalBasis ℝ F
  have hv : ∀ i, ‖v i‖ = 1 := fun i => hu i
  have hd : Pairwise (fun i j => v i ≠ v j) := by
    intro i j hij h
    exact hij (hi.injective (congrArg (fun z : F => (z : E)) h))
  have hc := general_interior_cosine_pos hN u hu hi a ha has hau
  have hcv : ∀ i j, i ≠ j → 0 < cosine (v i) (v j) := hc
  have hdim : 3 ≤ Fintype.card (Fin (Module.finrank ℝ F)) := by
    simpa only [Fintype.card_fin] using three_le_finrank_span hN u hi
  have hsecond (w : F) : shiftEnergySecond v x w ≤ 0 := by
    obtain ⟨α, hαs, hαu⟩ := span_variation_coordinates u a has hau w
    have hf := normalizedShift_eventually_feasible u hu (w : E) a α ha has hau hαs hαu
    have hm : IsLocalMax (fun t => energy (normalizedShift u (w : E) t) x) 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), energy (normalizedShift u (w : E) t) x ≤
        energy (normalizedShift u (w : E) 0) x
      filter_upwards [hf] with t ht
      rw [normalizedShift_zero u hu (w : E)]
      exact (isMaxOn_iff.mp hmax) _ ht
    change shiftEnergySecond u x (w : E) ≤ 0
    exact (jet_shift_energy u x hu hc (w : E)).second_nonpos_of_localMax hm
  have hle : (∑ l, shiftEnergySecond v x (b l)) ≤ 0 :=
    Finset.sum_nonpos (fun l _ => hsecond (b l))
  exact (not_lt_of_ge hle)
    (general_shiftEnergySecond_trace_pos b hdim (by omega) v x hv hx hd hcv)

theorem general_maximum_has_enclosing_omission [FiniteDimensional ℝ E]
    (hN : 4 ≤ N) (u : Fin N → E) (hu : u ∈ unitEnclosingSet N E)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i)
    (hmax : IsMaxOn (fun w => energy w x) (unitEnclosingSet N E) u) :
    EnclosingOmission u := by
  by_cases hi : AffineIndependent ℝ u
  · obtain ⟨a, ha, has, hau⟩ := hu.2
    by_cases hpos : ∀ i, 0 < a i
    · exact (general_no_interior_energy_maximum hN u hu.1 hi a hpos has hau x hx hmax).elim
    · push_neg at hpos
      obtain ⟨i, hi⟩ := hpos
      exact ⟨a, i, ha, has, hau, le_antisymm hi (ha i)⟩
  · exact enclosing_omission_of_affine_dependent u hu.2 hi

end ShieldsKazarinoff.Angular
