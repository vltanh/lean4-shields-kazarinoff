import ShieldsKazarinoff.AngularStrict
import ShieldsKazarinoff.SegmentBounds

/-!
# Shields' vertex–edge inequality

Four indexed points may be repeated for the weighted non-strict theorem.
For four distinct points the unweighted bound is strict. The point is
allowed anywhere in the closed convex hull, including at a vertex.

Uncompiled source draft. The only global analytic ingredient is the
half-angle theorem proved in `Angular`; the geometry uses closed segments.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
open FiniteGeometry

lemma tetra_weighted_edges_at_zero_vertex (V : Config) (a : Fin 4 → ℝ)
    (k : Fin 4) (hk : V k = 0) :
    pairSum (fun i j => a i * a j * segmentDistance0 (V i) (V j)) ≤
      ∑ i, a i ^ 2 * ‖V i‖ := by
  have h01 := segmentDistance0_weighted (V 0) (V 1) (a 0) (a 1)
  have h02 := segmentDistance0_weighted (V 0) (V 2) (a 0) (a 2)
  have h03 := segmentDistance0_weighted (V 0) (V 3) (a 0) (a 3)
  have h12 := segmentDistance0_weighted (V 1) (V 2) (a 1) (a 2)
  have h13 := segmentDistance0_weighted (V 1) (V 3) (a 1) (a 3)
  have h23 := segmentDistance0_weighted (V 2) (V 3) (a 2) (a 3)
  rw [pairSum_fin_four _ (fun i j => by rw [segmentDistance0_symm]; ring),
    Fin.sum_univ_four]
  fin_cases k <;>
    simp only [hk, norm_zero, segmentDistance0_zero_left, segmentDistance0_zero_right,
      mul_zero, zero_mul, zero_add, add_zero] at * <;> linarith

lemma tetra_edges_lt_at_zero_vertex (V : Config) (hV : Function.Injective V)
    (k : Fin 4) (hk : V k = 0) : edgeDistanceSum V 0 < vertexSum V 0 := by
  have h01 := segmentDistance0_lt_average (V 0) (V 1) (hV.ne (by decide))
  have h02 := segmentDistance0_lt_average (V 0) (V 2) (hV.ne (by decide))
  have h03 := segmentDistance0_lt_average (V 0) (V 3) (hV.ne (by decide))
  have h12 := segmentDistance0_lt_average (V 1) (V 2) (hV.ne (by decide))
  have h13 := segmentDistance0_lt_average (V 1) (V 3) (hV.ne (by decide))
  have h23 := segmentDistance0_lt_average (V 2) (V 3) (hV.ne (by decide))
  rw [edgeDistanceSum_fin_four]
  change segmentDistance0 (V 0) (V 1) + segmentDistance0 (V 0) (V 2) +
    segmentDistance0 (V 0) (V 3) + segmentDistance0 (V 1) (V 2) +
    segmentDistance0 (V 1) (V 3) + segmentDistance0 (V 2) (V 3) < _
  simp only [vertexSum, dist_zero_left, Fin.sum_univ_four]
  fin_cases k <;>
    simp only [hk, norm_zero, segmentDistance0_zero_left, segmentDistance0_zero_right,
      zero_add, add_zero] at * <;> linarith

/-- The weighted form includes arbitrary signs and coincident vertices. -/
theorem tetra_weighted_edges_le_at_zero (V : Config)
    (hP : Encloses V 0) (a : Fin 4 → ℝ) :
    pairSum (fun i j => a i * a j * segmentDistance0 (V i) (V j)) ≤
      ∑ i, a i ^ 2 * ‖V i‖ := by
  by_cases hz : ∃ i, V i = 0
  · obtain ⟨k, hk⟩ := hz
    exact tetra_weighted_edges_at_zero_vertex V a k hk
  have hV : ∀ i, V i ≠ 0 := by simpa only [not_exists] using hz
  let u : Fin 4 → E3 := fun i => direction (V i)
  let x : Fin 4 → ℝ := fun i => |a i| * Real.sqrt ‖V i‖
  have hu : ∀ i, ‖u i‖ = 1 := fun i => direction_norm _ (hV i)
  have he : Angular.Enclosing u := directions_enclosing V hV hP
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hpair (i j : Fin 4) (_ : i ≠ j) :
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
    _ ≤ ∑ i, x i ^ 2 := Angular.tetra_energy_le u hu he x hx
    _ = _ := hs

/-- Strictness for distinct points: either the directions are distinct,
or a coincident-direction pair makes the segment comparison strict. -/
theorem tetra_edges_lt_at_zero (V : Config) (hV : Function.Injective V)
    (hP : Encloses V 0) : edgeDistanceSum V 0 < vertexSum V 0 := by
  by_cases hz : ∃ i, V i = 0
  · obtain ⟨k, hk⟩ := hz
    exact tetra_edges_lt_at_zero_vertex V hV k hk
  have hn : ∀ i, V i ≠ 0 := by simpa only [not_exists] using hz
  let u : Fin 4 → E3 := fun i => direction (V i)
  let x : Fin 4 → ℝ := fun i => Real.sqrt ‖V i‖
  have hu : ∀ i, ‖u i‖ = 1 := fun i => direction_norm _ (hn i)
  have he : Angular.Enclosing u := directions_enclosing V hn hP
  have hx : ∀ i, 0 < x i := fun i => Real.sqrt_pos.mpr (norm_pos_iff.mpr (hn i))
  have hpair (i j : Fin 4) (_ : i ≠ j) :
      segmentDistance0 (V i) (V j) ≤ x i * x j * Angular.cosine (u i) (u j) :=
    segmentDistance0_le_angular _ _ (hn i) (hn j)
  have hs : (∑ i, x i ^ 2) = vertexSum V 0 := by
    simp only [x, Real.sq_sqrt (norm_nonneg _), vertexSum, dist_zero_left]
  by_cases hd : Pairwise (fun i j => u i ≠ u j)
  · calc
      edgeDistanceSum V 0 ≤ Angular.energy u x := pairSum_mono hpair
      _ < ∑ i, x i ^ 2 := Angular.tetra_energy_lt u hu he x (fun i => (hx i).le)
        hd ⟨0, hx 0⟩
      _ = vertexSum V 0 := hs
  · obtain ⟨i, j, hij, huij⟩ : ∃ i j, i ≠ j ∧ u i = u j := by
      simpa only [Pairwise, not_forall, not_imp, not_not] using hd
    have hstrict := segmentDistance0_lt_angular_of_direction_eq
      (V i) (V j) (hn i) (hn j) (hV.ne hij) huij
    calc
      edgeDistanceSum V 0 < Angular.energy u x := pairSum_lt hpair i j hij hstrict
      _ ≤ ∑ i, x i ^ 2 := Angular.tetra_energy_le u hu he x (fun i => (hx i).le)
      _ = vertexSum V 0 := hs

lemma segmentDistance0_translate (V : Config) (P : E3) (i j : Fin 4) :
    segmentDistance0 (translate V P i) (translate V P j) =
      Metric.infDist P (segment ℝ (V i) (V j)) := by
  have h := faceDistance_translate V P ({i, j} : Finset (Fin 4))
  simpa only [faceDistance_pair, segmentDistance0] using h

theorem shields_weighted_vertex_edge (V : Config) (P : E3)
    (hP : P ∈ carrier V) (a : Fin 4 → ℝ) :
    pairSum (fun i j => a i * a j * Metric.infDist P (segment ℝ (V i) (V j))) ≤
      ∑ i, a i ^ 2 * dist P (V i) := by
  have h := tetra_weighted_edges_le_at_zero (translate V P)
    (encloses_translate V P hP) a
  simpa only [segmentDistance0_translate, translate, dist_eq_norm, norm_sub_rev] using h

/-- Shields' K18(ii), for the six actual closed edges, including boundary P. -/
theorem shields_vertex_edge (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    faceDistanceSum V P 2 < vertexSum V P := by
  have hinj : Function.Injective (translate V P) := by
    intro i j hij
    apply hV.injective
    exact sub_right_inj.mp hij
  have h := tetra_edges_lt_at_zero (translate V P) hinj (encloses_translate V P hP)
  rw [edgeDistanceSum_translate, edgeDistanceSum_eq_faceDistanceSum] at h
  have hR : vertexSum (translate V P) 0 = vertexSum V P := radiusSum_translate V P
  rwa [hR] at h

end ShieldsKazarinoff
