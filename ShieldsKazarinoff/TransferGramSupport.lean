import ShieldsKazarinoff.TransferSupportCore

/-!
# The complementary-full-row Gram obstruction

The first variation is used only in the direction joining the two vertices
of an extra zero. Full complementary rows make its right-hand side vanish.
The resulting line orthogonality is precisely the hypothesis of the explicit
boundary Gram reduction. This file is an uncompiled draft.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

namespace FaceProjection

/-- Transport an actual closest-point row through a vertex permutation. -/
def reindexRow {V : Config} (e : Equiv.Perm (Fin 4)) (i : Fin 4)
    (p : FaceProjection V (e i)) : FaceProjection (reindex V e) i where
  coeff j := p.coeff (e j)
  nonneg j := p.nonneg (e j)
  sum_eq_one := (Equiv.sum_comp e p.coeff).trans p.sum_eq_one
  diagonal := p.diagonal
  minimizes := by
    rw [closedFace_reindex]
    change Metric.infDist 0 (closedFace V (e i)) = ‖∑ j, p.coeff (e j) • V (e j)‖
    rw [Equiv.sum_comp e (fun j => p.coeff j • V j)]
    exact p.minimizes

@[simp] lemma reindexRow_coeff {V : Config} (e : Equiv.Perm (Fin 4)) (i j : Fin 4)
    (p : FaceProjection V (e i)) : (reindexRow e i p).coeff j = p.coeff (e j) := rfl

lemma reindexRow_foot {V : Config} (e : Equiv.Perm (Fin 4)) (i : Fin 4)
    (p : FaceProjection V (e i)) : (reindexRow e i p).foot = p.foot := by
  exact Equiv.sum_comp e (fun j => p.coeff j • V j)

end FaceProjection

lemma remaining_two_coefficients_positive (r : Fin 4 → ℝ)
    (h0 : r 0 = 0) (h1 : r 1 = 0)
    (htwo : ∃ j k, j ≠ k ∧ 0 < r j ∧ 0 < r k) : 0 < r 2 ∧ 0 < r 3 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := htwo
  fin_cases j <;> fin_cases k <;> simp_all

theorem full_complementary_row_impossible (V : Config) (hV : Nondegenerate V)
    (p : (k : Fin 4) → FaceProjection V k)
    (w : Fin 4 → ℝ) (hw : ∀ k, 0 ≤ w k) (hws : (∑ k, w k) = 1)
    (hwV : (∑ k, w k • V k) = 0)
    (c : ℝ) (hc : 0 < c) (hr : ∀ k, V k ≠ 0)
    (hrows : TwoPositiveRows p) (i j : Fin 4) (hij : i ≠ j)
    (hzero : (p i).coeff j = 0) (hwij : 0 < w i + w j)
    (hvar : (c / ‖V j‖) * ⟪V j, V i - V j⟫_ℝ =
      ∑ k, (p k).coeff j * ⟪(p k).normal, V i - V j⟫_ℝ)
    (hfull : ∀ k, k ≠ i → k ≠ j → ∀ l, l ≠ k → 0 < (p k).coeff l) : False := by
  classical
  have hsum : (∑ k, (p k).coeff j * ⟪(p k).normal, V i - V j⟫_ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst k
      rw [hzero, zero_mul]
    by_cases hkj : k = j
    · subst k
      rw [(p j).diagonal, zero_mul]
    have hki' : i ≠ k := Ne.symm hki
    have hkj' : j ≠ k := Ne.symm hkj
    rw [inner_sub_right,
      (p k).normal_inner_eq (hfull k hki hkj i hki'),
      (p k).normal_inner_eq (hfull k hki hkj j hkj'),
      sub_self, mul_zero]
  have hline : ⟪V j, V i - V j⟫_ℝ = 0 := by
    rw [hsum] at hvar
    exact (mul_eq_zero.mp hvar).resolve_left
      (ne_of_gt (div_pos hc (norm_pos_iff.mpr (hr j))))
  obtain ⟨e, he0, he1⟩ := exists_perm_sending_pair
    (0 : Fin 4) 1 i j (by decide) hij
  let W : Config := reindex V e
  let w' : Fin 4 → ℝ := w ∘ e
  let p' : (k : Fin 4) → FaceProjection W k :=
    fun k => FaceProjection.reindexRow e k (p (e k))
  have hW : Nondegenerate W := nondegenerate_reindex hV e
  have hw' : ∀ k, 0 ≤ w' k := fun k => hw (e k)
  have hws' : (∑ k, w' k) = 1 := (Equiv.sum_comp e w).trans hws
  have hwW : (∑ k, w' k • W k) = 0 :=
    (Equiv.sum_comp e (fun k => w k • V k)).trans hwV
  have hw01 : 0 < w' 0 + w' 1 := by
    change 0 < w (e 0) + w (e 1)
    rw [he0, he1]
    exact hwij
  have hline' : ⟪W 1, W 0 - W 1⟫_ℝ = 0 := by
    change ⟪V (e 1), V (e 0) - V (e 1)⟫_ℝ = 0
    rw [he0, he1]
    exact hline
  have hp00 : (p' 0).coeff 0 = 0 := (p' 0).diagonal
  have hp01 : (p' 0).coeff 1 = 0 := by
    change (p (e 0)).coeff (e 1) = 0
    rw [he0, he1]
    exact hzero
  have htwo : ∃ a b, a ≠ b ∧ 0 < (p' 0).coeff a ∧ 0 < (p' 0).coeff b := by
    obtain ⟨a, b, hab, ha, hb⟩ := hrows (e 0)
    refine ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective h), ?_, ?_⟩
    · change 0 < (p (e 0)).coeff (e (e.symm a))
      simpa using ha
    · change 0 < (p (e 0)).coeff (e (e.symm b))
      simpa using hb
  obtain ⟨hp02, hp03⟩ := remaining_two_coefficients_positive
    (p' 0).coeff hp00 hp01 htwo
  have hfull' (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      ∀ l, l ≠ k → 0 < (p' k).coeff l := by
    intro l hlk
    change 0 < (p (e k)).coeff (e l)
    apply hfull (e k)
    · intro h
      exact hk0 (e.injective (h.trans he0.symm))
    · intro h
      exact hk1 (e.injective (h.trans he1.symm))
    · exact fun h => hlk (e.injective h)
  exact boundary_gram_obstruction W hW w' hw' hws' hwW hw01
    (p' 0) (p' 2) (p' 3) hline' hp01 hp02 hp03
    (hfull' 2 (by decide) (by decide)) (hfull' 3 (by decide) (by decide))

end ShieldsKazarinoff
