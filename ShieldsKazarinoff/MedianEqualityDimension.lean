module

public import ShieldsKazarinoff.MedianEquality

/-!
# Affine independence and dimension forced by median equality

The positive regular Gram condition implies affine independence and gives
a lower bound of `N-1` on the ambient dimension.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median
open FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma regular_weighted_column (V : ι → E) (P : E) (r : ℝ)
    (hV : RegularGram V P r) (S : Finset ι) (w : ι → ℝ)
    (i : ι) (hi : i ∈ S) :
    ⟪∑ j ∈ S, w j • (V j - P), V i - P⟫ =
      (∑ j ∈ S, w j) * (-(r ^ 2) / ((Fintype.card ι : ℝ) - 1)) +
        w i * (r ^ 2 - (-(r ^ 2) / ((Fintype.card ι : ℝ) - 1))) := by
  let c : ℝ := -(r ^ 2) / ((Fintype.card ι : ℝ) - 1)
  have hterm (j : ι) : w j * ⟪V j - P, V i - P⟫ =
      w j * c + if j = i then w i * (r ^ 2 - c) else 0 := by
    rw [hV]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hji, ite_eq_right hji]
      dsimp [c]
      ring
  rw [sum_inner]
  simp_rw [real_inner_smul_left, hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [c, hi]

omit [FiniteDimensional ℝ E] in
/-- A positive regular Gram configuration is an affinely independent simplex,
so the terminology in the equality classification is geometric. -/
theorem regular_affineIndependent (V : ι → E) (P : E) (r : ℝ)
    (hr : 0 < r) (hV : RegularGram V P r) (hN : 2 ≤ Fintype.card ι) :
    AffineIndependent ℝ V := by
  let c : ℝ := -(r ^ 2) / ((Fintype.card ι : ℝ) - 1)
  have hNr : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hc : c < 0 := by
    dsimp [c]
    exact div_neg_of_neg_of_pos (by nlinarith only [sq_pos_of_pos hr]) (by linarith)
  have hgap : 0 < r ^ 2 - c := by nlinarith only [sq_pos_of_pos hr, hc]
  apply affineIndependent_iff.mpr
  intro S w hw hv i hi
  have hcenter : (∑ j ∈ S, w j • (V j - P)) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hv, hw, zero_smul, sub_self]
  have hcol := regular_weighted_column V P r hV S w i hi
  rw [hcenter, inner_zero_left, hw, zero_mul, zero_add] at hcol
  have hz : w i * (r ^ 2 - c) = 0 := hcol.symm
  exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hgap)

theorem regular_dimension_bound (V : ι → E) (P : E) (r : ℝ)
    (hr : 0 < r) (hV : RegularGram V P r) (hN : 2 ≤ Fintype.card ι) :
    Fintype.card ι - 1 ≤ Module.finrank ℝ E := by
  have ha := regular_affineIndependent V P r hr hV hN
  have hcard := ha.card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (Set.range V))
  omega

/-- A nondegenerate equality configuration is an actual regular simplex of
dimension `N-1`, in particular its vertices are distinct. -/
theorem geometricMedian_equality_affineIndependent (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    AffineIndependent ℝ V := by
  apply regular_affineIndependent V P (radiusSum V P / (Fintype.card ι : ℝ))
  · exact div_pos hR (by exact_mod_cast (show 0 < Fintype.card ι by omega))
  · exact (geometricMedian_equality_iff_regular V P hP hN m hm hmN hR).mp heq
  · omega

theorem geometricMedian_equality_dimension_bound (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    Fintype.card ι - 1 ≤ Module.finrank ℝ E := by
  have ha := geometricMedian_equality_affineIndependent V P hP hN m hm hmN hR heq
  have hcard := ha.card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (Set.range V))
  omega

theorem geometricMedian_equality_affineDimension (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (heq : faceDistanceSum V P m =
      hierarchyCoefficient (Fintype.card ι) m * radiusSum V P) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range V)) = Fintype.card ι - 1 := by
  have ha := geometricMedian_equality_affineIndependent V P hP hN m hm hmN hR heq
  exact ha.finrank_vectorSpan (by omega)

/-- Below dimension `N-1` the median hierarchy is strict for every family
with positive total radius, at every nontrivial face size. -/
theorem geometricMedian_faceDistanceSum_lt_of_dimension (V : ι → E) (P : E)
    (hP : IsGeometricMedian V P) (hN : 3 ≤ Fintype.card ι)
    (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (hR : 0 < radiusSum V P)
    (hdim : Module.finrank ℝ E < Fintype.card ι - 1) :
    faceDistanceSum V P m < hierarchyCoefficient (Fintype.card ι) m * radiusSum V P := by
  apply lt_of_le_of_ne (geometricMedian_faceDistanceSum_le V P hP hN m hm hmN)
  intro heq
  have hbound := geometricMedian_equality_dimension_bound V P hP hN m hm hmN hR heq
  omega

end ShieldsKazarinoff.Median
