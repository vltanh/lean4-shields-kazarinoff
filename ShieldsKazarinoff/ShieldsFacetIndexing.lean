module

public import ShieldsKazarinoff.FinitePairs

/-!
# Facets and complementary pairs

Indexing closed convex hulls by vertex subsets identifies facets with
one omitted index and ridges with a pair of omitted indices.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff.FiniteGeometry

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma sum_complementary_subsets (f : Finset ι → ℝ) (m : ℕ)
    (hm : m ≤ Fintype.card ι) :
    (∑ S ∈ (univ : Finset ι).powersetCard m, f Sᶜ) =
      ∑ S ∈ (univ : Finset ι).powersetCard (Fintype.card ι - m), f S := by
  apply Finset.sum_bij (fun S _ => Sᶜ)
  · intro S hS
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, (Finset.mem_powersetCard.mp hS).2]
  · intro S hS T hT hST
    have h := congrArg (fun U : Finset ι => Uᶜ) hST
    simpa using h
  · intro T hT
    refine ⟨Tᶜ, ?_, by simp⟩
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, (Finset.mem_powersetCard.mp hT).2]
    omega
  · intro S hS
    rfl

lemma faceDistanceSum_codim_one (V : ι → E) (P : E)
    (hcard : 0 < Fintype.card ι) :
    faceDistanceSum V P (Fintype.card ι - 1) = facetDistanceSum V P := by
  rw [faceDistanceSum, ← sum_complementary_subsets (faceDistance V P) 1 (by omega)]
  simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.compl_singleton, facetDistanceSum]

lemma pairSum_complementary_faces (V : ι → E) (P : E)
    (hcard : 2 ≤ Fintype.card ι) :
    pairSum (fun i j => faceDistance V P ({i, j} : Finset ι)ᶜ) =
      faceDistanceSum V P (Fintype.card ι - 2) := by
  exact (pairSum_eq_subset_sum (fun S => faceDistance V P Sᶜ)).trans
    (sum_complementary_subsets (faceDistance V P) 2 hcard)

lemma facetDistanceSum_translate (V : ι → E) (P : E) :
    facetDistanceSum (translate V P) 0 = facetDistanceSum V P := by
  simp only [facetDistanceSum, faceDistance_translate]

end ShieldsKazarinoff.FiniteGeometry
