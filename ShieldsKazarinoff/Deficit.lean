import ShieldsKazarinoff.DeficitBox
import ShieldsKazarinoff.DeficitExceptional

/-!
# Public deficit norm theorem

This is the interface used by the supporting-plane argument. The imported
face lemmas, the exceptional coefficient range, and the strict ellipse lift
all have explicit proof scripts. No Lean compiler or build has been run on
this draft; absence of admissions is not a claim of successful elaboration.
-/

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff

theorem deficit_norm_le_one (d : DeficitData) : ‖d.repair‖ ≤ 1 := by
  by_cases ha : ∀ i, 0 < triCap d.beta i
  · have hbox := DeficitBox.box_le_one d ha d.horizontal (d.horizontal_in_box ha)
    have hlift := d.norm_sq_le_liftedValue
    rw [d.liftedValue_eq_boxValue ha] at hlift
    nlinarith [norm_nonneg d.repair]
  · push_neg at ha
    exact le_of_lt (DeficitExceptional.exceptional_norm_lt_one d ha)

/-- An equality vector has no nonzero vertical component attached to a
positive deficit.  This follows from strictness of the ellipse lift and does
not require the complete classification of sharp box configurations. -/
theorem deficit_norm_eq_one_horizontal (d : DeficitData) (h : ‖d.repair‖ = 1) :
    ∀ i, 0 < d.deficit i → d.vertical i = 0 := by
  have ha : ∀ i, 0 < triCap d.beta i := by
    by_contra hnot
    push_neg at hnot
    have hstrict := DeficitExceptional.exceptional_norm_lt_one d hnot
    linarith only [h, hstrict]
  have hcap : ∀ i, 0 < d.cap i := by
    intro i
    rw [d.cap_eq_triCap ha i]
    exact ha i
  have hbox : d.liftedValue ≤ 1 := by
    rw [d.liftedValue_eq_boxValue ha]
    exact DeficitBox.box_le_one d ha d.horizontal (d.horizontal_in_box ha)
  intro i hi
  by_contra hv
  have hstrict := d.norm_sq_lt_liftedValue hcap hi hv
  rw [h] at hstrict
  norm_num at hstrict
  linarith only [hbox, hstrict]

end ShieldsKazarinoff
