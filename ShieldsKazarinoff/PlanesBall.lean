module

public import ShieldsKazarinoff.Common

/-!
# Minimum enclosing balls and their supports

Compactness supplies a minimizer. Projecting the center onto the convex
hull of the active vertices gives a direction of strict descent if the
center lies outside that hull.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

def enclosingRadius (V : Config) (C : E3) : ℝ :=
  max (dist C (V 0)) (max (dist C (V 1)) (max (dist C (V 2)) (dist C (V 3))))

lemma dist_le_enclosingRadius (V : Config) (C : E3) (i : Fin 4) :
    dist C (V i) ≤ enclosingRadius V C := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma enclosingRadius_nonneg (V : Config) (C : E3) :
    0 ≤ enclosingRadius V C := dist_nonneg.trans (dist_le_enclosingRadius V C 0)

lemma enclosingRadius_lt {V : Config} {C : E3} {r : ℝ}
    (h : ∀ i, dist C (V i) < r) : enclosingRadius V C < r := by
  exact max_lt (h 0) (max_lt (h 1) (max_lt (h 2) (h 3)))

lemma enclosingRadius_attained (V : Config) (C : E3) :
    ∃ i, dist C (V i) = enclosingRadius V C := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i : Fin 4 => dist C (V i))
  refine ⟨i, le_antisymm (dist_le_enclosingRadius V C i) ?_⟩
  exact max_le (hi 0) (max_le (hi 1) (max_le (hi 2) (hi 3)))

lemma continuous_enclosingRadius (V : Config) : Continuous (enclosingRadius V) := by
  unfold enclosingRadius
  fun_prop

def IsMinimumBall (V : Config) (C : E3) : Prop :=
  ∀ X, enclosingRadius V C ≤ enclosingRadius V X

theorem exists_minimumBall (V : Config) : ∃ C, IsMinimumBall V C := by
  let r := enclosingRadius V (V 0)
  have hr : 0 ≤ r := enclosingRadius_nonneg V (V 0)
  obtain ⟨C, hC, hmin⟩ := (isCompact_closedBall (V 0) r).exists_isMinOn
    ⟨V 0, Metric.mem_closedBall_self hr⟩
    (continuous_enclosingRadius V).continuousOn
  refine ⟨C, fun X => ?_⟩
  by_cases hX : X ∈ Metric.closedBall (V 0) r
  · exact hmin hX
  · have hX' : r < dist X (V 0) := lt_of_not_ge hX
    have hCr : enclosingRadius V C ≤ r := hmin (Metric.mem_closedBall_self hr)
    exact hCr.trans (hX'.le.trans (dist_le_enclosingRadius V X 0))

lemma enclosingRadius_pos (V : Config) (hV : Nondegenerate V) (C : E3) :
    0 < enclosingRadius V C := by
  have h0 := dist_le_enclosingRadius V C 0
  have h1 := dist_le_enclosingRadius V C 1
  have hneq : V 0 ≠ V 1 := fun h => by
    have := hV.injective h
    norm_num at this
  by_contra! hn
  have hC0 : C = V 0 := dist_eq_zero.mp (le_antisymm (h0.trans hn) dist_nonneg)
  have hC1 : C = V 1 := dist_eq_zero.mp (le_antisymm (h1.trans hn) dist_nonneg)
  exact hneq (hC0.symm.trans hC1)

def activeIndices (V : Config) (C : E3) : Set (Fin 4) :=
  {i | dist C (V i) = enclosingRadius V C}

def activeVertices (V : Config) (C : E3) : Set E3 := V '' activeIndices V C

lemma activeVertices_nonempty (V : Config) (C : E3) :
    (activeVertices V C).Nonempty := by
  obtain ⟨i, hi⟩ := enclosingRadius_attained V C
  exact ⟨V i, i, hi, rfl⟩

lemma activeVertices_finite (V : Config) (C : E3) :
    (activeVertices V C).Finite := (Set.toFinite (activeIndices V C)).image V

lemma dist_convex_combination_le (C Q A : E3) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    dist ((1 - ε) • C + ε • Q) A ≤ (1 - ε) * dist C A + ε * dist Q A := by
  have heq : ((1 - ε) • C + ε • Q) - A =
      (1 - ε) • (C - A) + ε • (Q - A) := by module
  rw [dist_eq_norm, heq]
  calc
    ‖(1 - ε) • (C - A) + ε • (Q - A)‖ ≤
      ‖(1 - ε) • (C - A)‖ + ‖ε • (Q - A)‖ := norm_add_le _ _
    _ = (1 - ε) * dist C A + ε * dist Q A := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hε1), abs_of_nonneg hε,
        dist_eq_norm, dist_eq_norm]

/-- The minimum-ball center belongs to the convex hull of its boundary vertices.
The proof gives the separating direction by a Hilbert-space projection. -/
theorem minimumBall_center_mem_activeHull {V : Config} {C : E3}
    (hmin : IsMinimumBall V C) : C ∈ convexHull ℝ (activeVertices V C) := by
  classical
  let K := convexHull ℝ (activeVertices V C)
  have hKne : K.Nonempty := (activeVertices_nonempty V C).convexHull
  have hKcompact : IsCompact K := (activeVertices_finite V C).isCompact_convexHull ℝ
  obtain ⟨Q, hQ, hQmin⟩ := exists_norm_eq_iInf_of_complete_convex
    hKne hKcompact.isComplete (convex_convexHull ℝ _) C
  have hproject : ∀ X ∈ K, ⟪C - Q, X - Q⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (show Convex ℝ K from convex_convexHull ℝ _) hQ).mp hQmin
  by_contra hC
  have hCQ : C ≠ Q := fun h => hC ((congrArg (· ∈ K) h).mpr hQ)
  let r := enclosingRadius V C
  let δ := dist C Q
  have hδ : 0 < δ := dist_pos.mpr hCQ
  have hr : 0 ≤ r := enclosingRadius_nonneg V C
  have hactive : ∀ i ∈ activeIndices V C, dist Q (V i) < r := by
    intro i hi
    have hVi : V i ∈ K := subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    have hp := hproject (V i) hVi
    have hn := norm_sub_sq_real (C - Q) (V i - Q)
    have heq : (C - Q) - (V i - Q) = C - V i := by abel
    rw [heq] at hn
    have hrad : ‖C - V i‖ = r := by simpa [activeIndices, dist_eq_norm, r] using hi
    have hdel : ‖C - Q‖ = δ := by simp [δ, dist_eq_norm]
    have hdist : ‖V i - Q‖ = dist Q (V i) := by rw [dist_eq_norm, norm_sub_rev]
    rw [hrad, hdel, hdist] at hn
    nlinarith [show 0 ≤ dist Q (V i) from dist_nonneg]
  let f : Fin 4 → ℝ := fun i =>
    if i ∈ activeIndices V C then 1 else (r - dist C (V i)) / (2 * (δ + 1))
  have hf : ∀ i, 0 < f i := by
    intro i
    dsimp [f]
    split_ifs with hi
    · norm_num
    · apply div_pos
      · have hle : dist C (V i) ≤ r := dist_le_enclosingRadius V C i
        have hne : dist C (V i) ≠ r := hi
        exact sub_pos.mpr (lt_of_le_of_ne hle hne)
      · positivity
  obtain ⟨j, hj⟩ := Finite.exists_min f
  let ε := min 1 (f j)
  have hε : 0 < ε := lt_min (by norm_num) (hf j)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεf : ∀ i, ε ≤ f i := fun i => (min_le_right _ _).trans (hj i)
  let M := (1 - ε) • C + ε • Q
  have hMC : dist M C = ε * δ := by
    rw [dist_eq_norm]
    have heq : M - C = ε • (Q - C) := by dsimp [M]; module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    congr 1
    simpa [δ, dist_eq_norm] using norm_sub_rev Q C
  have hM : ∀ i, dist M (V i) < r := by
    intro i
    by_cases hi : i ∈ activeIndices V C
    · have hmix := dist_convex_combination_le C Q (V i) hε.le hε1
      have hrad : dist C (V i) = r := hi
      have hq := hactive i hi
      have hstrict := mul_lt_mul_of_pos_left hq hε
      dsimp [M] at *
      nlinarith
    · have hbound := hεf i
      simp only [f, if_neg hi] at hbound
      have hden : 0 < 2 * (δ + 1) := by positivity
      have hsmall := (le_div_iff₀ hden).mp hbound
      have hgap : 0 < r - dist C (V i) := by
        have hle := dist_le_enclosingRadius V C i
        exact sub_pos.mpr (lt_of_le_of_ne hle hi)
      have htri := dist_triangle M C (V i)
      rw [hMC] at htri
      nlinarith [mul_pos hε hδ]
  exact (not_lt_of_ge (hmin M)) (enclosingRadius_lt hM)

/-- Positive weights select the minimal active support automatically: the four
vertices of a nondegenerate tetrahedron are affinely independent.  No distance
inequality appears among these fields. -/
structure BallSupport (V : Config) where
  center : E3
  minimum : IsMinimumBall V center
  weight : Fin 4 → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : (∑ i, weight i) = 1
  combination : (∑ i, weight i • V i) = center
  boundary : ∀ i, 0 < weight i → dist center (V i) = enclosingRadius V center

theorem exists_ballSupport (V : Config) : Nonempty (BallSupport V) := by
  obtain ⟨C, hC⟩ := exists_minimumBall V
  obtain ⟨w, hw, hs, hz, hc⟩ :=
    indexedHull_barycentric V (activeIndices V C) (minimumBall_center_mem_activeHull hC)
  refine ⟨⟨C, hC, w, hw, hs, hc, ?_⟩⟩
  intro i hi
  by_contra hn
  have := hz i hn
  linarith

namespace BallSupport

def indices {V : Config} (s : BallSupport V) : Finset (Fin 4) :=
  Finset.univ.filter fun i => 0 < s.weight i

lemma mem_indices {V : Config} (s : BallSupport V) (i : Fin 4) :
    i ∈ s.indices ↔ 0 < s.weight i := by simp [indices]

lemma weight_eq_zero_of_not_mem {V : Config} (s : BallSupport V) {i : Fin 4}
    (hi : i ∉ s.indices) : s.weight i = 0 := by
  have := not_lt.mp (fun h => hi ((s.mem_indices i).mpr h))
  exact le_antisymm this (s.weight_nonneg i)

lemma indices_nonempty {V : Config} (s : BallSupport V) : s.indices.Nonempty := by
  by_contra hn
  have hz : ∀ i, s.weight i = 0 := by
    intro i
    exact s.weight_eq_zero_of_not_mem fun hi => hn ⟨i, hi⟩
  have := s.weight_sum
  simp [hz] at this

lemma card_indices_le_four {V : Config} (s : BallSupport V) : s.indices.card ≤ 4 := by
  simpa using Finset.card_le_card (Finset.subset_univ s.indices)

lemma card_indices_ge_two {V : Config} (hV : Nondegenerate V) (s : BallSupport V) :
    2 ≤ s.indices.card := by
  have hcpos : 0 < s.indices.card := s.indices_nonempty.card_pos
  by_contra hn
  have hc : s.indices.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hzero : ∀ j, j ≠ i → s.weight j = 0 := by
    intro j hji
    apply s.weight_eq_zero_of_not_mem
    simp [hi, hji]
  have hsum : (∑ j, s.weight j) = s.weight i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact hzero j hji
    · simp
  have hwi : s.weight i = 1 := hsum.symm.trans s.weight_sum
  have hcomb : (∑ j, s.weight j • V j) = V i := by
    rw [Finset.sum_eq_single i]
    · simp [hwi]
    · intro j _ hji
      simp [hzero j hji]
    · simp
  have hC : s.center = V i := s.combination.symm.trans hcomb
  have hboundary := s.boundary i (by rw [hwi]; norm_num)
  have hr := enclosingRadius_pos V hV s.center
  rw [show dist s.center (V i) = 0 by rw [hC, dist_self]] at hboundary
  exact hr.ne' hboundary.symm

theorem cardinal_cases {V : Config} (hV : Nondegenerate V) (s : BallSupport V) :
    s.indices.card = 2 ∨ s.indices.card = 3 ∨ s.indices.card = 4 := by
  have hl := card_indices_ge_two hV s
  have hu := s.card_indices_le_four
  omega

end BallSupport
end ShieldsKazarinoff
