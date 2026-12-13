import ShieldsKazarinoff.FiniteGeometry

/-!
# Unordered pairs and actual closed edges

The factor `1/2` removes the two orientations of each indexed edge. The
fiber argument below identifies this notation with the powerset definition
of the sum over all two-vertex closed faces. Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.FiniteGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairSum (f : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, if i ≠ j then f i j else 0) / 2

lemma pairSum_mono {f g : ι → ι → ℝ}
    (h : ∀ i j, i ≠ j → f i j ≤ g i j) : pairSum f ≤ pairSum g := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · simp only [if_pos hij]
    exact h i j hij

lemma pairSum_lt {f g : ι → ι → ℝ}
    (h : ∀ i j, i ≠ j → f i j ≤ g i j)
    (i j : ι) (hij : i ≠ j) (hij' : f i j < g i j) :
    pairSum f < pairSum g := by
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  apply Finset.sum_lt_sum
  · intro a _
    apply Finset.sum_le_sum
    intro b _
    by_cases hab : a = b
    · simp [hab]
    · simpa only [if_pos hab] using h a b hab
  · refine ⟨i, mem_univ i, ?_⟩
    apply Finset.sum_lt_sum
    · intro b _
      by_cases hib : i = b
      · simp [hib]
      · simpa only [if_pos hib] using h i b hib
    · exact ⟨j, mem_univ j, by simpa only [if_pos hij] using hij'⟩

lemma pairSum_nonneg {f : ι → ι → ℝ}
    (h : ∀ i j, i ≠ j → 0 ≤ f i j) : 0 ≤ pairSum f := by
  have hh := pairSum_mono (f := fun _ _ => 0) h
  simpa [pairSum] using hh

lemma sum_offDiagonal (f : ι → ι → ℝ) :
    (∑ i, ∑ j, if i ≠ j then f i j else 0) =
      (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  have hrow (i : ι) :
      (∑ j, if i ≠ j then f i j else 0) = (∑ j, f i j) - f i i := by
    have hsplit :
        (∑ j, if i ≠ j then f i j else 0) + f i i = ∑ j, f i j := by
      calc
        _ = (∑ j, if i ≠ j then f i j else 0) +
            ∑ j, if j = i then f i j else 0 := by simp
        _ = ∑ j, ((if i ≠ j then f i j else 0) +
            if j = i then f i j else 0) := (Finset.sum_add_distrib).symm
        _ = ∑ j, f i j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : i = j
          · simp [h]
          · simp [h, Ne.symm h]
    linarith
  simp_rw [hrow]
  exact Finset.sum_sub_distrib

lemma pairSum_endpoint_average (r : ι → ℝ) :
    pairSum (fun i j => (r i + r j) / 2) =
      ((Fintype.card ι : ℝ) - 1) / 2 * ∑ i, r i := by
  rw [pairSum, sum_offDiagonal]
  simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

lemma pairSum_eq_subset_sum (f : Finset ι → ℝ) :
    pairSum (fun i j => f {i, j}) =
      ∑ S ∈ (univ : Finset ι).powersetCard 2, f S := by
  let T : Finset (ι × ι) := (univ : Finset ι).offDiag
  let U : Finset (Finset ι) := (univ : Finset ι).powersetCard 2
  let g : ι × ι → Finset ι := fun p => {p.1, p.2}
  have hmap : ∀ p ∈ T, g p ∈ U := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [g, hp']⟩
  have hfiber (S : Finset ι) (hS : S ∈ U) :
      (∑ p ∈ T with g p = S, f S) = 2 * f S := by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp
      (Finset.mem_powersetCard.mp hS).2
    have hset : T.filter (fun p => g p = {i, j}) = {(i, j), (j, i)} := by
      ext p
      rcases p with ⟨a, b⟩
      simp only [T, g, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hab, habij⟩
        have ha : a = i ∨ a = j := by
          have : a ∈ ({i, j} : Finset ι) := habij ▸ (by simp)
          simpa using this
        have hb : b = i ∨ b = j := by
          have : b ∈ ({i, j} : Finset ι) := habij ▸ (by simp)
          simpa using this
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      · rintro (h | h) <;> cases h <;> simp [hij, Ne.symm hij, Finset.pair_comm]
    rw [hset]
    have hpair : (i, j) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
    simp [hpair, two_mul]
  have hsum : (∑ p ∈ T, f (g p)) = 2 * ∑ S ∈ U, f S := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmap f]
    calc
      _ = ∑ S ∈ U, 2 * f S := Finset.sum_congr rfl (fun S hS => hfiber S hS)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hT : T = (univ ×ˢ univ).filter (fun p : ι × ι => p.1 ≠ p.2) := by
    ext p
    simp [T]
  rw [hT, Finset.sum_filter, Finset.sum_product] at hsum
  dsimp [g, U] at hsum
  unfold pairSum
  linarith

lemma pairSum_fin_four (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ i j, f i j = f j i) :
    pairSum f = f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  norm_num [pairSum, Fin.sum_univ_four]
  rw [hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, hf 3 2]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def edgeDistanceSum (V : ι → E) (P : E) : ℝ :=
  pairSum (fun i j => Metric.infDist P (segment ℝ (V i) (V j)))

lemma edgeDistanceSum_fin_four (V : Fin 4 → E) (P : E) :
    edgeDistanceSum V P =
      Metric.infDist P (segment ℝ (V 0) (V 1)) +
      Metric.infDist P (segment ℝ (V 0) (V 2)) +
      Metric.infDist P (segment ℝ (V 0) (V 3)) +
      Metric.infDist P (segment ℝ (V 1) (V 2)) +
      Metric.infDist P (segment ℝ (V 1) (V 3)) +
      Metric.infDist P (segment ℝ (V 2) (V 3)) :=
  pairSum_fin_four _ (fun i j => by rw [segment_symm])

lemma edgeDistanceSum_eq_faceDistanceSum (V : ι → E) (P : E) :
    edgeDistanceSum V P = faceDistanceSum V P 2 := by
  unfold edgeDistanceSum
  simp_rw [← faceDistance_pair]
  exact pairSum_eq_subset_sum (faceDistance V P)

lemma edgeDistanceSum_translate (V : ι → E) (P : E) :
    edgeDistanceSum (translate V P) 0 = edgeDistanceSum V P := by
  rw [edgeDistanceSum_eq_faceDistanceSum, faceDistanceSum_translate,
    edgeDistanceSum_eq_faceDistanceSum]

end ShieldsKazarinoff.FiniteGeometry
