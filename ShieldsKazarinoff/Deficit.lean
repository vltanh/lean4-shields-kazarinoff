module

public import ShieldsKazarinoff.DeficitBox
public import ShieldsKazarinoff.DeficitExceptional

/-!
# The deficit norm bound

The box bound and the exceptional coefficient estimate bound the repair
vector used in the supporting-plane argument. The strict ellipse lift
forces its positive-deficit directions to be horizontal at equality.
-/

@[expose] public section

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
  · push Not at ha
    exact le_of_lt (DeficitExceptional.exceptional_norm_lt_one d ha)

/-- The direction at each positive deficit is horizontal when the repair
vector has norm one. -/
theorem deficit_norm_eq_one_horizontal (d : DeficitData) (h : ‖d.repair‖ = 1) :
    ∀ i, 0 < d.deficit i → d.vertical i = 0 := by
  have ha : ∀ i, 0 < triCap d.beta i := by
    by_contra hnot
    push Not at hnot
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
