import ShieldsKazarinoff.TransferBoundary

/-!
# Exhaustion of the barycentric strata

Two zero coefficients put the point on an edge. With exactly one zero it
is in the relative interior of a facet; with none it is in the interior.
The permutation is constructed as two transpositions, not enumerated.
Uncompiled draft with explicit proof scripts.
-/

noncomputable section

open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff

lemma exists_perm_sending_pair {α : Type*} [DecidableEq α]
    (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm α, e a = c ∧ e b = d := by
  let f : Equiv.Perm α := Equiv.swap a c
  have hfa : f a = c := Equiv.swap_apply_left a c
  have hfb : f b ≠ c := by
    intro heq
    exact hab (f.injective (hfa.trans heq.symm))
  let g : Equiv.Perm α := Equiv.swap (f b) d
  refine ⟨f.trans g, ?_, ?_⟩
  · change g (f a) = c
    rw [hfa]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hfb) hcd
  · change Equiv.swap (f b) d (f b) = d
    exact Equiv.swap_apply_left _ _

lemma edgeAtZero_of_two_zero_coefficients (V : Config) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hcomb : (∑ i, w i • V i) = 0)
    (i j : Fin 4) (hij : i ≠ j) (hi : w i = 0) (hj : w j = 0) :
    EdgeAtZero V := by
  obtain ⟨e, he2, he3⟩ := exists_perm_sending_pair
    (2 : Fin 4) 3 i j (by decide) hij
  have hew2 : w (e 2) = 0 := by rw [he2, hi]
  have hew3 : w (e 3) = 0 := by rw [he3, hj]
  have hs' : (∑ k : Fin 4, w (e k)) = 1 :=
    (Equiv.sum_comp e w).trans hs
  have hcomb' : (∑ k : Fin 4, w (e k) • V (e k)) = 0 :=
    (Equiv.sum_comp e (fun k => w k • V k)).trans hcomb
  have hs01 : w (e 0) + w (e 1) = 1 := by
    simpa [Fin.sum_univ_succ, hew2, hew3] using hs'
  have hc01 : w (e 0) • V (e 0) + w (e 1) • V (e 1) = 0 := by
    simpa [Fin.sum_univ_succ, hew2, hew3] using hcomb'
  exact ⟨e, w (e 0), w (e 1), hw _, hw _, hs01, hc01⟩

/-- The classification also holds for degenerate configurations; no
uniqueness of the chosen convex representation is needed. -/
theorem zero_strata_of_mem (V : Config) (h0 : (0 : E3) ∈ carrier V) :
    EdgeAtZero V ∨ FacetAtZero V ∨ InteriorAtZero V := by
  classical
  obtain ⟨w, hw, hs, hcomb⟩ := carrier_barycentric h0
  by_cases hpos : ∀ i, 0 < w i
  · exact Or.inr (Or.inr ⟨w, hpos, hs, hcomb⟩)
  · push_neg at hpos
    obtain ⟨i, hi⟩ := hpos
    have hwi : w i = 0 := le_antisymm hi (hw i)
    by_cases hrest : ∀ j, j ≠ i → 0 < w j
    · exact Or.inr (Or.inl ⟨i, w, hwi, hrest, hs, hcomb⟩)
    · push_neg at hrest
      obtain ⟨j, hji, hj⟩ := hrest
      have hwj : w j = 0 := le_antisymm hj (hw j)
      exact Or.inl (edgeAtZero_of_two_zero_coefficients V w hw hs hcomb
        i j (Ne.symm hji) hwi hwj)

theorem zero_strata (V : Config) (_hV : Nondegenerate V)
    (h0 : (0 : E3) ∈ carrier V) :
    EdgeAtZero V ∨ FacetAtZero V ∨ InteriorAtZero V :=
  zero_strata_of_mem V h0

end ShieldsKazarinoff
