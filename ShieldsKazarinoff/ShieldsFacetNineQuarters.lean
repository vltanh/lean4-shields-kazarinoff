import ShieldsKazarinoff.NineQuartersGeometry
import ShieldsKazarinoff.NineQuartersCuts

/-!
# The unrestricted closed-edge / closed-face coefficient nine quarters

This source constructs the scalar cut data from the actual nearest-face
normals. Hlawka's inequality and the two explicit dual witnesses supply
all hypotheses of the scalar proof. Boundary observation points are
included. All source is uncompiled; no optimality of nine quarters is
asserted.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace NineQuarters
open FiniteGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def geometricCutData (u : Fin 4 → E) (a : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j)) : CutData where
  a := a 0
  b := a 1
  c := a 2
  d := a 3
  x := pairNorm u a 0 1
  y := pairNorm u a 0 2
  z := pairNorm u a 0 3
  ha := ha 0
  hb := ha 1
  hc := ha 2
  hd := ha 3
  hsum := by simpa only [Fin.sum_univ_four] using hs
  ha_half := Angular.balance_weight_le_half u hu a ha hs hb 0
  hb_half := Angular.balance_weight_le_half u hu a ha hs hb 1
  hc_half := Angular.balance_weight_le_half u hu a ha hs hb 2
  hd_half := Angular.balance_weight_le_half u hu a ha hs hb 3
  hx := (three_pair_norms_pos u a hu ha hs hb hcos).1
  hy := (three_pair_norms_pos u a hu ha hs hb hcos).2.1
  hz := (three_pair_norms_pos u a hu ha hs hb hcos).2.2
  hden := Hlawka.balanced_unit_pair_norm_sum_le_one u a hu ha hs hb
  hx_ab := pairNorm_le u a hu ha 0 1
  hx_cd := by rw [(opposite_pair_norms u a hb).1]; exact pairNorm_le u a hu ha 2 3
  hy_ac := pairNorm_le u a hu ha 0 2
  hy_bd := by rw [(opposite_pair_norms u a hb).2.1]; exact pairNorm_le u a hu ha 1 3
  hz_ad := pairNorm_le u a hu ha 0 3
  hz_bc := by rw [(opposite_pair_norms u a hb).2.2]; exact pairNorm_le u a hu ha 1 2

def pairLower (u : Fin 4 → E) (a h : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  max (a i * h i + a j * h j) (a j * h i + a i * h j) / pairNorm u a i j

lemma pairLower_symm (u : Fin 4 → E) (a h : Fin 4 → ℝ) (i j : Fin 4) :
    pairLower u a h i j = pairLower u a h j i := by
  simp only [pairLower, pairNorm_symm u a i j, add_comm]

private theorem ordered_normal_bound (u : Fin 4 → E) (a h : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j))
    (hh : ∀ i, 0 ≤ h i) (hord : Monotone h) :
    (9 / 4 : ℝ) * (∑ i, h i) ≤ pairSum (pairLower u a h) := by
  let D := geometricCutData u a hu ha hs hb hcos
  have h01 : h 0 ≤ h 1 := hord (by decide)
  have h02 : h 0 ≤ h 2 := hord (by decide)
  have h03 : h 0 ≤ h 3 := hord (by decide)
  have h12 : h 1 ≤ h 2 := hord (by decide)
  have h13 : h 1 ≤ h 3 := hord (by decide)
  have h23 : h 2 ≤ h 3 := hord (by decide)
  have hl := ordered_weighted_bound D (h 0) (h 1) (h 2) (h 3)
    (hh 0) h01 h12 h23
  obtain ⟨hd01, hd02, hd03⟩ := opposite_pair_norms u a hb
  convert hl using 1
  · simp only [Fin.sum_univ_four]
  · rw [pairSum_fin_four _ (pairLower_symm u a h)]
    dsimp only [pairLower]
    rw [ordered_pair_numerator _ _ _ _ h01,
      ordered_pair_numerator _ _ _ _ h02,
      ordered_pair_numerator _ _ _ _ h03,
      ordered_pair_numerator _ _ _ _ h12,
      ordered_pair_numerator _ _ _ _ h13,
      ordered_pair_numerator _ _ _ _ h23,
      ← hd03, ← hd02, ← hd01]
    rfl

/-- The finite cut estimate applies to every nonnegative height vector;
sorting is only a permutation, and no order is assumed geometrically. -/
theorem normal_bound (u : Fin 4 → E) (a h : Fin 4 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : (∑ i, a i) = 1) (hb : (∑ i, a i • u i) = 0)
    (hcos : ∀ i j, i ≠ j → 0 < Angular.cosine (u i) (u j))
    (hh : ∀ i, 0 ≤ h i) :
    (9 / 4 : ℝ) * (∑ i, h i) ≤ pairSum (pairLower u a h) := by
  let σ := Tuple.sort h
  have hsp : (∑ i, a (σ i)) = 1 := (Equiv.sum_comp σ a).trans hs
  have hbp : (∑ i, a (σ i) • u (σ i)) = 0 :=
    (Equiv.sum_comp σ (fun i => a i • u i)).trans hb
  have hcp : ∀ i j, i ≠ j → 0 < Angular.cosine (u (σ i)) (u (σ j)) := by
    intro i j hij
    exact hcos (σ i) (σ j) (σ.injective.ne hij)
  have hl := ordered_normal_bound (u ∘ σ) (a ∘ σ) (h ∘ σ)
    (fun i => hu (σ i)) (fun i => ha (σ i)) hsp hbp hcp
    (fun i => hh (σ i)) (Tuple.monotone_sort h)
  have hsum : (∑ i, (h ∘ σ) i) = ∑ i, h i := Equiv.sum_comp σ h
  have hpairs : pairSum (pairLower (u ∘ σ) (a ∘ σ) (h ∘ σ)) =
      pairSum (pairLower u a h) := pairSum_permute (pairLower u a h) σ
  rwa [hsum, hpairs] at hl

end NineQuarters

namespace Facets
open FiniteGeometry NineQuarters

theorem edge_face_nine_quarters_zero (V : Config) (hV : Nondegenerate V)
    (hP : (0 : E3) ∈ carrier V) :
    (9 / 4 : ℝ) * closedFaceSum V 0 ≤ edgeDistanceSum V 0 := by
  obtain ⟨a, ha, hs, hb⟩ := normal_enclosing V hV hP
  have hc := cosine_pos V hV hP
  have hl := NineQuarters.normal_bound (normal V hV) a (height V)
    (normal_unit V hV) ha hs hb hc (height_nonneg V)
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      pairLower (normal V hV) a (height V) i j ≤ ridgeDistance V i j := by
    apply (Metric.le_infDist (ridge_nonempty V i j)).mpr
    intro z hz
    obtain ⟨hi, hj⟩ := ridge_inner_lower V hV hP i j hz
    have hd := pairNorm_pos (normal V hV) a (normal_unit V hV) ha hs hb hc i j hij
    simpa only [pairLower, pairNorm, dist_zero_left] using
      two_pair_certificates (normal V hV i) (normal V hV j) z
        (normal_unit V hV i) (normal_unit V hV j) (a i) (a j)
        (height V i) (height V j) (ha i) (ha j) hi hj hd
  have hbnd := hl.trans (pairSum_mono hpair)
  rwa [sum_height_eq, ridge_sum_eq_edge_sum] at hbnd

end Facets

/-- Universal nine-quarters lower coefficient for actual closed edges and
triangular faces, including every boundary observation point. -/
theorem shields_edge_face_nine_quarters (V : Config) (hV : Nondegenerate V)
    (P : E3) (hP : P ∈ carrier V) :
    (9 / 4 : ℝ) * closedFaceSum V P ≤ FiniteGeometry.edgeDistanceSum V P := by
  let W := FiniteGeometry.translate V P
  have hW : Nondegenerate W := Facets.nondegenerate_translate V hV P
  have h0 : (0 : E3) ∈ carrier W := FiniteGeometry.encloses_translate V P hP
  have h := Facets.edge_face_nine_quarters_zero W hW h0
  rw [← FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.facetDistanceSum_translate, FiniteGeometry.e3_facetDistanceSum,
    FiniteGeometry.edgeDistanceSum_translate] at h
  exact h

end ShieldsKazarinoff
