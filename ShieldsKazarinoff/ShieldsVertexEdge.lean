module

public import ShieldsKazarinoff.AngularStrict
public import ShieldsKazarinoff.ShieldsVertexGeneral

/-!
# Shields' tetrahedral vertex–edge inequality

The weighted bound allows repeated vertices. For distinct vertices the
unweighted inequality is strict. The observation point can lie anywhere in
the convex hull, and the edge distances are to closed segments.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
open FiniteGeometry

lemma tetra_weighted_edges_at_zero_vertex (V : Config) (a : Fin 4 → ℝ)
    (k : Fin 4) (hk : V k = 0) :
    pairSum (fun i j => a i * a j * segmentDistance0 (V i) (V j)) ≤
      ∑ i, a i ^ 2 * ‖V i‖ := by
  have h := VertexGeneral.weighted_edges_at_zero_vertex (by decide : 2 ≤ 4) V a k hk
  norm_num at h
  exact h

lemma tetra_edges_lt_at_zero_vertex (V : Config) (hV : Function.Injective V)
    (k : Fin 4) (hk : V k = 0) : edgeDistanceSum V 0 < vertexSum V 0 := by
  have h := VertexGeneral.edges_lt_at_zero_vertex (by decide : 4 ≤ 4) V hV k hk
  norm_num at h
  exact h

/-- The weighted form includes arbitrary signs and coincident vertices. -/
theorem tetra_weighted_edges_le_at_zero (V : Config)
    (hP : Encloses V 0) (a : Fin 4 → ℝ) :
    pairSum (fun i j => a i * a j * segmentDistance0 (V i) (V j)) ≤
      ∑ i, a i ^ 2 * ‖V i‖ := by
  have h := VertexGeneral.weighted_edges_le_at_zero (by decide : 4 ≤ 4) V hP a
  norm_num at h
  exact h

/-- The strict vertex–edge bound for distinct points enclosing zero. -/
theorem tetra_edges_lt_at_zero (V : Config) (hV : Function.Injective V)
    (hP : Encloses V 0) : edgeDistanceSum V 0 < vertexSum V 0 := by
  have h := VertexGeneral.edges_lt_at_zero (by decide : 4 ≤ 4) V hV hP
  norm_num at h
  exact h

lemma segmentDistance0_translate (V : Config) (P : E3) (i j : Fin 4) :
    segmentDistance0 (translate V P i) (translate V P j) =
      Metric.infDist P (segment ℝ (V i) (V j)) := by
  exact VertexGeneral.segment_distance_translate V P i j

theorem shields_weighted_vertex_edge (V : Config) (P : E3)
    (hP : P ∈ carrier V) (a : Fin 4 → ℝ) :
    pairSum (fun i j => a i * a j * Metric.infDist P (segment ℝ (V i) (V j))) ≤
      ∑ i, a i ^ 2 * dist P (V i) := by
  have h := shields_weighted_vertex_edge_general (by decide : 4 ≤ 4) V P hP a
  norm_num at h
  exact h

/-- Shields' K18(ii) for closed edges and observation points on the boundary
or in the interior. -/
theorem shields_vertex_edge (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    faceDistanceSum V P 2 < vertexSum V P := by
  have h := shields_vertex_edge_general (by decide : 4 ≤ 4) V hV.injective P hP
  norm_num at h
  exact h

end ShieldsKazarinoff
