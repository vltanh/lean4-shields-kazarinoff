module

public import ShieldsKazarinoff.NearAntipodalFiveHalves

/-!
# Explicit angle certificates for the coefficient five halves

The rational allocations give weight to the two ends of each pair. Each
row sums to `5/2`, and the corresponding vectors have norm at most one
under the stated angle hypotheses. The allocation bounds the sum of
distances to closed edges in terms of the closed triangular facet distances.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace FiveHalvesAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite, explicit dual witness. The norm inequalities are checked
from the angle assumptions by the constructors below. -/
structure Allocation (s : Fin 4 → Fin 4 → ℝ) where
  weight : Fin 4 → Fin 4 → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  diagonal : ∀ i, weight i i = 0
  row : ∀ i, (∑ j, weight i j) = (5 / 2 : ℝ)
  admissible : ∀ i j, i < j →
    weight i j ^ 2 + weight j i ^ 2 +
      2 * s i j * weight i j * weight j i ≤ 1

lemma weighted_threshold_le_norm (u v z : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (ha : a ≤ ⟪u, z⟫) (hb : b ≤ ⟪v, z⟫)
    (hsq : l ^ 2 + m ^ 2 + 2 * ⟪u, v⟫ * l * m ≤ 1) :
    l * a + m * b ≤ ‖z‖ := by
  let w := l • u + m • v
  have hw : ‖w‖ ^ 2 = l ^ 2 + m ^ 2 + 2 * ⟪u, v⟫ * l * m := by
    dsimp [w]
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  have hleft : l * a + m * b ≤ ⟪w, z⟫ := by
    dsimp [w]
    simp only [inner_add_left, real_inner_smul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hl)
      (mul_le_mul_of_nonneg_left hb hm)
  exact hleft.trans ((real_inner_le_norm w z).trans
    (by simpa using mul_le_mul_of_nonneg_right hw1 (norm_nonneg z)))

/-- Summation of the six pair witnesses; no height signs are needed when
all four coefficient sums are exactly the target. -/
lemma allocation_sum (s : Fin 4 → Fin 4 → ℝ) (A : Allocation s)
    (h : Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hsymm : ∀ i j, q i j = q j i)
    (hpair : ∀ i j, i < j →
      A.weight i j * h i + A.weight j i * h j ≤ q i j) :
    (5 / 2 : ℝ) * (∑ i, h i) ≤ FiniteGeometry.pairSum q := by
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h03 := hpair 0 3 (by decide)
  have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide)
  have h23 := hpair 2 3 (by decide)
  have hid :
      (A.weight 0 1 * h 0 + A.weight 1 0 * h 1) +
      (A.weight 0 2 * h 0 + A.weight 2 0 * h 2) +
      (A.weight 0 3 * h 0 + A.weight 3 0 * h 3) +
      (A.weight 1 2 * h 1 + A.weight 2 1 * h 2) +
      (A.weight 1 3 * h 1 + A.weight 3 1 * h 3) +
      (A.weight 2 3 * h 2 + A.weight 3 2 * h 3) =
      (5 / 2 : ℝ) * (h 0 + h 1 + h 2 + h 3) := by
    calc
      _ = (∑ j, A.weight 0 j) * h 0 + (∑ j, A.weight 1 j) * h 1 +
          (∑ j, A.weight 2 j) * h 2 + (∑ j, A.weight 3 j) * h 3 := by
        simp only [Fin.sum_univ_four, A.diagonal, zero_add, add_zero]
        ring
      _ = _ := by rw [A.row, A.row, A.row, A.row]; ring
  rw [Fin.sum_univ_four, FiniteGeometry.pairSum_fin_four q hsymm]
  linarith

/-- Two incident pairs with inner products at most `-29/35`. -/
def incident (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, s i j ≤ 1)
    (h01 : s 0 1 ≤ -(29 / 35 : ℝ)) (h02 : s 0 2 ≤ -(29 / 35 : ℝ)) :
    Allocation s := by
  let l : Fin 4 → Fin 4 → ℝ :=
    ![![0, 5/4, 5/4, 0], ![7/4, 0, 1/2, 1/4],
      ![7/4, 1/2, 0, 1/4], ![1, 3/4, 3/4, 0]]
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l] <;>
      nlinarith [hs 0 3, hs 1 2, hs 1 3, hs 2 3]

/-- Two disjoint pairs with inner products at most `-7/9`. -/
def disjoint (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, s i j ≤ 1)
    (h01 : s 0 1 ≤ -(7 / 9 : ℝ)) (h23 : s 2 3 ≤ -(7 / 9 : ℝ)) :
    Allocation s := by
  let l : Fin 4 → Fin 4 → ℝ :=
    ![![0, 3/2, 1/2, 1/2], ![3/2, 0, 1/2, 1/2],
      ![1/2, 1/2, 0, 3/2], ![1/2, 1/2, 3/2, 0]]
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l] <;>
      nlinarith [hs 0 2, hs 0 3, hs 1 2, hs 1 3]

/-- Three pairs incident to one normal, with products at most `-7/9`. -/
def star (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, s i j ≤ 1)
    (h01 : s 0 1 ≤ -(7 / 9 : ℝ))
    (h02 : s 0 2 ≤ -(7 / 9 : ℝ))
    (h03 : s 0 3 ≤ -(7 / 9 : ℝ)) : Allocation s := by
  let l : Fin 4 → Fin 4 → ℝ :=
    ![![0, 5/6, 5/6, 5/6], ![3/2, 0, 1/2, 1/2],
      ![3/2, 1/2, 0, 1/2], ![3/2, 1/2, 1/2, 0]]
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l] <;>
      nlinarith [hs 1 2, hs 1 3, hs 2 3]

/-- A path: its end edges have product at most `-3/4`, and its middle
edge has product at most `-1/2`. -/
def path (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, s i j ≤ 1)
    (h01 : s 0 1 ≤ -(3 / 4 : ℝ))
    (h12 : s 1 2 ≤ -(1 / 2 : ℝ))
    (h23 : s 2 3 ≤ -(3 / 4 : ℝ)) : Allocation s := by
  let l : Fin 4 → Fin 4 → ℝ :=
    ![![0, 3/2, 1/2, 1/2], ![1, 0, 1, 1/2],
      ![1/2, 1, 0, 1], ![1/2, 1/2, 3/2, 0]]
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l] <;>
      nlinarith [hs 0 2, hs 0 3, hs 1 3]

/-- One moderately obtuse pair when all six products are nonpositive. -/
def obtusePair (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, i < j → s i j ≤ 0)
    (h01 : s 0 1 ≤ -(137 / 169 : ℝ)) : Allocation s := by
  let l : Fin 4 → Fin 4 → ℝ :=
    ![![0, 13/8, 7/16, 7/16], ![13/8, 0, 7/16, 7/16],
      ![115/128, 115/128, 0, 45/64], ![115/128, 115/128, 45/64, 0]]
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l] <;>
      nlinarith [hs 0 2 (by decide), hs 0 3 (by decide), hs 1 2 (by decide),
        hs 1 3 (by decide), hs 2 3 (by decide)]

/-- A strongly obtuse core triangle with a nonacute star. -/
def obtuseCore (s : Fin 4 → Fin 4 → ℝ)
    (h01 : s 0 1 ≤ 0) (h02 : s 0 2 ≤ 0) (h03 : s 0 3 ≤ 0)
    (h12 : s 1 2 ≤ -(721 / 1521 : ℝ))
    (h13 : s 1 3 ≤ -(721 / 1521 : ℝ))
    (h23 : s 2 3 ≤ -(721 / 1521 : ℝ)) : Allocation s := by
  let l : Fin 4 → Fin 4 → ℝ :=
    ![![0, 5/6, 5/6, 5/6], ![11/20, 0, 39/40, 39/40],
      ![11/20, 39/40, 0, 39/40], ![11/20, 39/40, 39/40, 0]]
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l]
  · intro i; fin_cases i <;> norm_num [l, Fin.sum_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l] <;> nlinarith

/-- Six elementary, explicit sufficient conditions. -/
def Region (s : Fin 4 → Fin 4 → ℝ) : Prop :=
  (s 0 1 ≤ -(29/35 : ℝ) ∧ s 0 2 ≤ -(29/35 : ℝ)) ∨
  (s 0 1 ≤ -(7/9 : ℝ) ∧ s 2 3 ≤ -(7/9 : ℝ)) ∨
  (s 0 1 ≤ -(7/9 : ℝ) ∧ s 0 2 ≤ -(7/9 : ℝ) ∧ s 0 3 ≤ -(7/9 : ℝ)) ∨
  (s 0 1 ≤ -(3/4 : ℝ) ∧ s 1 2 ≤ -(1/2 : ℝ) ∧ s 2 3 ≤ -(3/4 : ℝ)) ∨
  ((∀ i j, i < j → s i j ≤ 0) ∧ s 0 1 ≤ -(137/169 : ℝ)) ∨
  (s 0 1 ≤ 0 ∧ s 0 2 ≤ 0 ∧ s 0 3 ≤ 0 ∧
    s 1 2 ≤ -(721/1521 : ℝ) ∧ s 1 3 ≤ -(721/1521 : ℝ) ∧
    s 2 3 ≤ -(721/1521 : ℝ))

lemma region_has_allocation (s : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, s i j ≤ 1) (h : Region s) : Nonempty (Allocation s) := by
  rcases h with h | h | h | h | h | h
  · exact ⟨incident s hs h.1 h.2⟩
  · exact ⟨disjoint s hs h.1 h.2⟩
  · exact ⟨star s hs h.1 h.2.1 h.2.2⟩
  · exact ⟨path s hs h.1 h.2.1 h.2.2⟩
  · exact ⟨obtusePair s h.1 h.2⟩
  · exact ⟨obtuseCore s h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2⟩

end FiveHalvesAngles

namespace Facets
open FiniteGeometry FiveHalvesAngles

lemma ridge_weighted_allocation (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) (i j : Fin 4) (l m : ℝ)
    (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hangle : l ^ 2 + m ^ 2 +
      2 * ⟪normal V hV i, normal V hV j⟫ * l * m ≤ 1) :
    l * height V i + m * height V j ≤ ridgeDistance V i j := by
  obtain ⟨Y, hY, hmin⟩ := (indexedFace_compact V _).exists_infDist_eq_dist
    (ridge_nonempty V i j) 0
  rw [dist_zero_left] at hmin
  obtain ⟨hi, hj⟩ := ridge_inner_lower V hV hP i j hY
  have hb := weighted_threshold_le_norm _ _ Y
    (normal_unit V hV i) (normal_unit V hV j)
    (height V i) (height V j) l m hl hm hi hj hangle
  rw [← hmin] at hb
  exact hb

theorem edge_face_five_halves_angle_region_zero
    (V : Config) (hV : Nondegenerate V) (hP : (0 : E3) ∈ carrier V)
    (σ : Equiv.Perm (Fin 4))
    (hregion : Region (fun i j => ⟪normal V hV (σ i), normal V hV (σ j)⟫)) :
    (5 / 2 : ℝ) * closedFaceSum V 0 ≤ edgeDistanceSum V 0 := by
  let s : Fin 4 → Fin 4 → ℝ := fun i j =>
    ⟪normal V hV (σ i), normal V hV (σ j)⟫
  have hs : ∀ i j, s i j ≤ 1 := by
    intro i j
    simpa only [s, normal_unit, one_mul] using
      real_inner_le_norm (normal V hV (σ i)) (normal V hV (σ j))
  obtain ⟨A⟩ := region_has_allocation s hs hregion
  let h : Fin 4 → ℝ := fun i => height V (σ i)
  let q : Fin 4 → Fin 4 → ℝ := fun i j => ridgeDistance V (σ i) (σ j)
  have hsymm : ∀ i j, q i j = q j i := by
    intro i j
    exact ridgeDistance_symm V (σ i) (σ j)
  have hpair : ∀ i j, i < j →
      A.weight i j * h i + A.weight j i * h j ≤ q i j := by
    intro i j hij
    exact ridge_weighted_allocation V hV hP (σ i) (σ j)
      (A.weight i j) (A.weight j i) (A.nonneg i j) (A.nonneg j i)
      (A.admissible i j hij)
  have hb := allocation_sum s A h q hsymm hpair
  have hsum : (∑ i, h i) = ∑ i, height V i := Equiv.sum_comp σ (height V)
  have hpairs : pairSum q = pairSum (ridgeDistance V) :=
    NineQuarters.pairSum_permute (ridgeDistance V) σ
  rw [hsum, hpairs, sum_height_eq, ridge_sum_eq_edge_sum] at hb
  exact hb

end Facets

/-- Public geometric conclusion for each of the six angle regions, after
translating the observation point and permuting the four facet indices. -/
theorem shields_edge_face_five_halves_angle_region
    (V : Config) (hV : Nondegenerate V) (P : E3) (hP : P ∈ carrier V)
    (σ : Equiv.Perm (Fin 4))
    (hregion : FiveHalvesAngles.Region (fun i j =>
      ⟪Facets.normal (FiniteGeometry.translate V P)
          (Facets.nondegenerate_translate V hV P) (σ i),
        Facets.normal (FiniteGeometry.translate V P)
          (Facets.nondegenerate_translate V hV P) (σ j)⟫)) :
    (5 / 2 : ℝ) * closedFaceSum V P ≤ FiniteGeometry.edgeDistanceSum V P := by
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := Facets.edge_face_five_halves_angle_region_zero W hW h0 σ hregion
  rw [← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.edgeDistanceSum_translate] at h
  exact h

end ShieldsKazarinoff
