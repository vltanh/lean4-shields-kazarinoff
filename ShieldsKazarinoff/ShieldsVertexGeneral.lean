import ShieldsKazarinoff.AngularGeneral
import ShieldsKazarinoff.FinitePairsGeneral
import ShieldsKazarinoff.SegmentBounds

/-!
# Shields' vertex–edge inequality in arbitrary dimension

For `N ≥ 4` points whose closed convex hull contains `P`, the weighted
edge sum is at most `(N - 2) / 2` times the weighted radius sum. The
unweighted inequality is strict when the points are distinct. The result
does not require affine independence or a full-dimensional hull.

Points equal to `P` are treated by deleting their zero row of edge
distances; no enclosure assertion is made about the remaining directions.
All distances are to actual closed segments. Uncompiled source draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
open FiniteGeometry

namespace VertexGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}

lemma weighted_edges_at_zero_vertex (hN : 2 ≤ N) (V : Fin N → E)
    (a : Fin N → ℝ) (k : Fin N) (hk : V k = 0) :
    pairSum (fun i j => a i * a j * segmentDistance0 (V i) (V j)) ≤
      ((N : ℝ) - 2) / 2 * ∑ i, a i ^ 2 * ‖V i‖ := by
  let S : Finset (Fin N) := univ.erase k
  let r : Fin N → ℝ := fun i => a i ^ 2 * ‖V i‖
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 := by
    simp only [S, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsum : (∑ i ∈ S, r i) = ∑ i, r i := by
    simp only [S, Finset.sum_erase_eq_sub (Finset.mem_univ k), r,
      hk, norm_zero, mul_zero, sub_zero]
  calc
    _ = pairSumOn S (fun i j => a i * a j * segmentDistance0 (V i) (V j)) :=
      pairSum_eq_erase_of_zero _ k (by intro j; simp [hk]) (by intro i; simp [hk])
    _ ≤ pairSumOn S (fun i j => (r i + r j) / 2) := by
      apply pairSumOn_mono
      intro i _ j _ _
      have h := segmentDistance0_weighted (V i) (V j) (a i) (a j)
      dsimp [r]
      linarith
    _ = ((S.card : ℝ) - 1) / 2 * ∑ i ∈ S, r i :=
      pairSumOn_endpoint_average S r
    _ = _ := by rw [hcard, hsum]; dsimp [r]; ring

lemma edges_lt_at_zero_vertex (hN : 4 ≤ N) (V : Fin N → E)
    (hV : Function.Injective V) (k : Fin N) (hk : V k = 0) :
    edgeDistanceSum V 0 < ((N : ℝ) - 2) / 2 * radiusSum V 0 := by
  let S : Finset (Fin N) := univ.erase k
  have hcardNat : S.card = N - 1 := by
    simp only [S, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 := by
    rw [hcardNat, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsum : (∑ i ∈ S, ‖V i‖) = radiusSum V 0 := by
    simp only [S, Finset.sum_erase_eq_sub (Finset.mem_univ k), hk,
      norm_zero, sub_zero, radiusSum, dist_zero_left]
  obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp
    (show 1 < S.card by omega)
  change pairSum (fun i j => segmentDistance0 (V i) (V j)) < _
  calc
    _ = pairSumOn S (fun i j => segmentDistance0 (V i) (V j)) :=
      pairSum_eq_erase_of_zero _ k (by intro b; simp [hk]) (by intro a; simp [hk])
    _ < pairSumOn S (fun i j => (‖V i‖ + ‖V j‖) / 2) := by
      apply pairSumOn_lt S
        (fun a _ b _ hab => (segmentDistance0_lt_average _ _ (hV.ne hab)).le)
        i hi j hj hij
      exact segmentDistance0_lt_average _ _ (hV.ne hij)
    _ = ((S.card : ℝ) - 1) / 2 * ∑ i ∈ S, ‖V i‖ :=
      pairSumOn_endpoint_average S (fun i => ‖V i‖)
    _ = _ := by rw [hcard, hsum]; ring

theorem weighted_edges_le_at_zero (hN : 4 ≤ N) (V : Fin N → E)
    (hP : Encloses V 0) (a : Fin N → ℝ) :
    pairSum (fun i j => a i * a j * segmentDistance0 (V i) (V j)) ≤
      ((N : ℝ) - 2) / 2 * ∑ i, a i ^ 2 * ‖V i‖ := by
  by_cases hz : ∃ i, V i = 0
  · obtain ⟨k, hk⟩ := hz
    exact weighted_edges_at_zero_vertex (by omega) V a k hk
  have hV : ∀ i, V i ≠ 0 := by simpa only [not_exists] using hz
  let u : Fin N → E := fun i => direction (V i)
  let x : Fin N → ℝ := fun i => |a i| * Real.sqrt ‖V i‖
  have hu : ∀ i, ‖u i‖ = 1 := fun i => direction_norm _ (hV i)
  have he : Angular.Enclosing u := directions_enclosing V hV hP
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hpair (i j : Fin N) (_ : i ≠ j) :
      a i * a j * segmentDistance0 (V i) (V j) ≤
        x i * x j * Angular.cosine (u i) (u j) := by
    have habs : a i * a j ≤ |a i| * |a j| := by
      simpa only [abs_mul] using le_abs_self (a i * a j)
    calc
      _ ≤ (|a i| * |a j|) * segmentDistance0 (V i) (V j) :=
        mul_le_mul_of_nonneg_right habs (segmentDistance0_nonneg _ _)
      _ ≤ (|a i| * |a j|) * (Real.sqrt ‖V i‖ * Real.sqrt ‖V j‖ *
          Angular.cosine (direction (V i)) (direction (V j))) :=
        mul_le_mul_of_nonneg_left (segmentDistance0_le_angular _ _ (hV i) (hV j))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by dsimp [x, u]; ring
  have hs : (∑ i, x i ^ 2) = ∑ i, a i ^ 2 * ‖V i‖ := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [x, mul_pow, sq_abs, Real.sq_sqrt (norm_nonneg _)]
  calc
    _ ≤ Angular.energy u x := pairSum_mono hpair
    _ ≤ ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 :=
      Angular.general_energy_le (by omega) u hu he x hx
    _ = _ := by rw [hs]

theorem edges_lt_at_zero (hN : 4 ≤ N) (V : Fin N → E)
    (hV : Function.Injective V) (hP : Encloses V 0) :
    edgeDistanceSum V 0 < ((N : ℝ) - 2) / 2 * radiusSum V 0 := by
  by_cases hz : ∃ i, V i = 0
  · obtain ⟨k, hk⟩ := hz
    exact edges_lt_at_zero_vertex hN V hV k hk
  have hn : ∀ i, V i ≠ 0 := by simpa only [not_exists] using hz
  let u : Fin N → E := fun i => direction (V i)
  let x : Fin N → ℝ := fun i => Real.sqrt ‖V i‖
  have hu : ∀ i, ‖u i‖ = 1 := fun i => direction_norm _ (hn i)
  have he : Angular.Enclosing u := directions_enclosing V hn hP
  have hx : ∀ i, 0 < x i := fun i => Real.sqrt_pos.mpr (norm_pos_iff.mpr (hn i))
  have hpair (i j : Fin N) (_ : i ≠ j) :
      segmentDistance0 (V i) (V j) ≤ x i * x j * Angular.cosine (u i) (u j) :=
    segmentDistance0_le_angular _ _ (hn i) (hn j)
  have hs : (∑ i, x i ^ 2) = radiusSum V 0 := by
    simp only [x, Real.sq_sqrt (norm_nonneg _), radiusSum, dist_zero_left]
  by_cases hd : Pairwise (fun i j => u i ≠ u j)
  · calc
      edgeDistanceSum V 0 ≤ Angular.energy u x := pairSum_mono hpair
      _ < ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 :=
        Angular.general_energy_lt hN u hu he x (fun i => (hx i).le)
          hd ⟨⟨0, by omega⟩, hx _⟩
      _ = _ := by rw [hs]
  · obtain ⟨i, j, hij, huij⟩ : ∃ i j, i ≠ j ∧ u i = u j := by
      simpa only [Pairwise, not_forall, not_imp, not_not] using hd
    have hstrict := segmentDistance0_lt_angular_of_direction_eq
      (V i) (V j) (hn i) (hn j) (hV.ne hij) huij
    calc
      edgeDistanceSum V 0 < Angular.energy u x := pairSum_lt hpair i j hij hstrict
      _ ≤ ((N : ℝ) - 2) / 2 * ∑ i, x i ^ 2 :=
        Angular.general_energy_le (by omega) u hu he x (fun i => (hx i).le)
      _ = _ := by rw [hs]

lemma segment_distance_translate (V : Fin N → E) (P : E) (i j : Fin N) :
    segmentDistance0 (translate V P i) (translate V P j) =
      Metric.infDist P (segment ℝ (V i) (V j)) := by
  have h := faceDistance_translate V P ({i, j} : Finset (Fin N))
  simpa only [faceDistance_pair, segmentDistance0] using h

end VertexGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}

/-- Weighted Shields for `N ≥ 4` indexed points in any finite-dimensional
real inner-product space. The weights may have arbitrary signs. -/
theorem shields_weighted_vertex_edge_general (hN : 4 ≤ N)
    (V : Fin N → E) (P : E) (hP : Encloses V P) (a : Fin N → ℝ) :
    pairSum (fun i j => a i * a j * Metric.infDist P (segment ℝ (V i) (V j))) ≤
      ((N : ℝ) - 2) / 2 * ∑ i, a i ^ 2 * dist P (V i) := by
  have h := VertexGeneral.weighted_edges_le_at_zero hN (translate V P)
    (encloses_translate V P hP) a
  simpa only [VertexGeneral.segment_distance_translate, translate,
    dist_eq_norm, norm_sub_rev] using h

/-- The strict unweighted theorem assumes only distinctness and enclosure. -/
theorem shields_vertex_edge_general (hN : 4 ≤ N) (V : Fin N → E)
    (hV : Function.Injective V) (P : E) (hP : Encloses V P) :
    faceDistanceSum V P 2 < ((N : ℝ) - 2) / 2 * radiusSum V P := by
  have hinj : Function.Injective (translate V P) := by
    intro i j hij
    exact hV (sub_right_inj.mp hij)
  have h := VertexGeneral.edges_lt_at_zero hN (translate V P) hinj
    (encloses_translate V P hP)
  rwa [edgeDistanceSum_translate, edgeDistanceSum_eq_faceDistanceSum,
    radiusSum_translate] at h

/-- The `n`-simplex specialization, with the dimension visible in the
coefficient. The containing ambient space need not have dimension `n`. -/
theorem shields_simplex_vertex_edge (n : ℕ) (hn : 3 ≤ n)
    (V : Fin (n + 1) → E) (hV : AffineIndependent ℝ V)
    (P : E) (hP : Encloses V P) :
    faceDistanceSum V P 2 < ((n : ℝ) - 1) / 2 * radiusSum V P := by
  have h := shields_vertex_edge_general (by omega) V hV.injective P hP
  convert h using 1 <;> push_cast <;> ring

end ShieldsKazarinoff
