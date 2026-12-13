module

public import ShieldsKazarinoff.DeficitFaces

/-!
# The deficit box bound

Separate convexity reduces the bound to the vertices when `boxLambda β ≤ 1`.
Otherwise compactness gives a maximum, which is bounded by its coordinate
pattern using the face and interior estimates.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff
namespace DeficitBox

def IsVertex (β x : Triple) : Prop := ∀ i, x i = 0 ∨ x i = triCap β i

lemma round_coordinate (β x : Triple) (hx : InDeficitBox β x)
    (hlam : boxLambda β ≤ 1) (i : Fin 3) :
    ∃ y : Triple, InDeficitBox β y ∧ boxValue β x ≤ boxValue β y ∧
      (y i = 0 ∨ y i = triCap β i) ∧ (∀ j, j ≠ i → y j = x j) := by
  classical
  by_cases hg : 0 ≤ boxGradient β x i
  · refine ⟨Function.update x i (triCap β i), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self]
        exact ⟨le_trans (hx i).1 (hx i).2, le_rfl⟩
      · simpa [Function.update_of_ne hji] using hx j
    · have hid := box_update_identity β x i (triCap β i - x i)
      rw [show x i + (triCap β i - x i) = triCap β i by ring] at hid
      have h₁ := mul_nonneg hg (sub_nonneg.mpr (hx i).2)
      have h₂ := mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg (triCap β i - x i))
      linarith only [hid, h₁, h₂]
    · exact Or.inr (Function.update_self _ _ _)
    · intro j hji
      exact Function.update_of_ne hji _ _
  · refine ⟨Function.update x i 0, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self]
        exact ⟨le_rfl, le_trans (hx i).1 (hx i).2⟩
      · simpa [Function.update_of_ne hji] using hx j
    · have hid := box_update_identity β x i (-x i)
      rw [add_neg_cancel] at hid
      have h₁ := mul_nonneg_of_nonpos_of_nonpos (le_of_lt (lt_of_not_ge hg))
        (neg_nonpos.mpr (hx i).1)
      have h₂ := mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg (-x i))
      linarith only [hid, h₁, h₂]
    · exact Or.inl (Function.update_self _ _ _)
    · intro j hji
      exact Function.update_of_ne hji _ _

lemma vertex_dominates (β x : Triple) (hx : InDeficitBox β x)
    (hlam : boxLambda β ≤ 1) :
    ∃ y : Triple, InDeficitBox β y ∧ IsVertex β y ∧ boxValue β x ≤ boxValue β y := by
  obtain ⟨y₀, hy₀, hvalue₀, hv₀, heq₀⟩ := round_coordinate β x hx hlam 0
  obtain ⟨y₁, hy₁, hvalue₁, hv₁, heq₁⟩ := round_coordinate β y₀ hy₀ hlam 1
  obtain ⟨y₂, hy₂, hvalue₂, hv₂, heq₂⟩ := round_coordinate β y₁ hy₁ hlam 2
  refine ⟨y₂, hy₂, ?_, le_trans hvalue₀ (le_trans hvalue₁ hvalue₂)⟩
  intro i
  fin_cases i
  · change y₂ 0 = 0 ∨ y₂ 0 = triCap β 0
    rw [heq₂ 0 (by decide), heq₁ 0 (by decide)]
    exact hv₀
  · change y₂ 1 = 0 ∨ y₂ 1 = triCap β 1
    rw [heq₂ 1 (by decide)]
    exact hv₁
  · exact hv₂

lemma vertex_value (d : DeficitData) (x : Triple) (hx : IsVertex d.beta x) :
    boxValue d.beta x = ‖∑ i, x i • d.v i‖ ^ 2 := by
  have hvar : (∑ i, x i * (triCap d.beta i - x i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases hx i with hi | hi <;> simp [hi]
  rw [boxValue, hvar, mul_zero, add_zero, ← d.horizontal_norm_sq x]

lemma upper_corner_less_some_pair (d : DeficitData)
    (ha : ∀ i, 0 < triCap d.beta i) :
    ∃ i, boxValue d.beta (triCap d.beta) <
      boxValue d.beta (Function.update (triCap d.beta) i 0) := by
  classical
  let W : E3 := ∑ i, triCap d.beta i • d.v i
  have hupper : IsVertex d.beta (triCap d.beta) := fun _ => Or.inr rfl
  have hpair (i : Fin 3) : IsVertex d.beta (Function.update (triCap d.beta) i 0) := by
    intro j
    by_cases hji : j = i
    · subst j
      exact Or.inl (Function.update_self _ _ _)
    · exact Or.inr (Function.update_of_ne hji _ _)
  have hpairVec (i : Fin 3) :
      (∑ j, (Function.update (triCap d.beta) i 0) j • d.v j) =
        W - triCap d.beta i • d.v i := by
    dsimp [W]
    fin_cases i <;> simp [Fin.sum_univ_succ, Function.update_apply] <;> abel
  by_contra hnot
  push Not at hnot
  have hinner (i : Fin 3) : 0 < ⟪W, d.v i⟫ := by
    have hm := hnot i
    rw [vertex_value d _ (hpair i), vertex_value d _ hupper, hpairVec] at hm
    change ‖W - triCap d.beta i • d.v i‖ ^ 2 ≤ ‖W‖ ^ 2 at hm
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, d.v_norm,
      mul_one, Real.norm_eq_abs, sq_abs] at hm
    by_contra hbad
    have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (ha i)) (le_of_not_gt hbad)
    nlinarith only [hm, hp, sq_pos_of_pos (ha i)]
  have hpos : 0 < ∑ i, d.beta i * ⟪W, d.v i⟫ :=
    Finset.sum_pos (fun i _ => mul_pos (d.beta_pos i) (hinner i)) Finset.univ_nonempty
  have hz : (∑ i, d.beta i * ⟪W, d.v i⟫) = 0 := by
    calc
      _ = ⟪W, ∑ i, d.beta i • d.v i⟫ := by
        simp only [inner_sum, real_inner_smul_right]
      _ = 0 := by rw [d.balance]; simp
  linarith only [hpos, hz]

lemma upper_corner_lt_one (d : DeficitData) (ha : ∀ i, 0 < triCap d.beta i) :
    boxValue d.beta (triCap d.beta) < 1 := by
  obtain ⟨i, hi⟩ := upper_corner_less_some_pair d ha
  have hx : InDeficitBox d.beta (Function.update (triCap d.beta) i 0) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      exact ⟨le_rfl, le_of_lt (ha i)⟩
    · simpa [Function.update_of_ne hji] using And.intro (le_of_lt (ha j)) (le_refl (triCap d.beta j))
  have hlower := DeficitFaces.lower_face_le_one d ha _ hx
    ⟨i, Function.update_self _ _ _⟩
  exact lt_of_lt_of_le hi hlower

lemma vertex_le_one (d : DeficitData) (ha : ∀ i, 0 < triCap d.beta i)
    (x : Triple) (hx : InDeficitBox d.beta x) (hv : IsVertex d.beta x) :
    boxValue d.beta x ≤ 1 := by
  by_cases hz : ∃ i, x i = 0
  · exact DeficitFaces.lower_face_le_one d ha x hx hz
  · have he : x = triCap d.beta := by
      funext i
      exact (hv i).resolve_left (fun hi => hz ⟨i, hi⟩)
    rw [he]
    exact le_of_lt (upper_corner_lt_one d ha)

theorem box_le_one (d : DeficitData) (ha : ∀ i, 0 < triCap d.beta i)
    (x : Triple) (hx : InDeficitBox d.beta x) : boxValue d.beta x ≤ 1 := by
  classical
  by_cases hlam : boxLambda d.beta ≤ 1
  · obtain ⟨y, hy, hv, hvalue⟩ := vertex_dominates d.beta x hx hlam
    exact le_trans hvalue (vertex_le_one d ha y hy hv)
  have hlam' : 1 < boxLambda d.beta := lt_of_not_ge hlam
  obtain ⟨y, hy, hmax⟩ := exists_box_maximizer d.beta (fun i => le_of_lt (ha i))
  apply le_trans (hmax x hx)
  by_cases hz : ∃ i, y i = 0
  · exact DeficitFaces.lower_face_le_one d ha y hy hz
  have hypos (i : Fin 3) : 0 < y i :=
    lt_of_le_of_ne (hy i).1 (Ne.symm (fun hi => hz ⟨i, hi⟩))
  have hfree (i : Fin 3) (hi : y i ≠ triCap d.beta i) :
      y i < triCap d.beta i := lt_of_le_of_ne (hy i).2 hi
  by_cases h₀ : y 0 = triCap d.beta 0
  · by_cases h₁ : y 1 = triCap d.beta 1
    · by_cases h₂ : y 2 = triCap d.beta 2
      · have he : y = triCap d.beta := by
          funext i
          fin_cases i <;> assumption
        rw [he]
        exact le_of_lt (upper_corner_lt_one d ha)
      · apply le_of_lt (DeficitFaces.two_upper_lt_one d ha y hy hmax hlam' hypos
          2 (hfree 2 h₂) ?_)
        intro j hj
        fin_cases j <;> simp_all
    · by_cases h₂ : y 2 = triCap d.beta 2
      · apply le_of_lt (DeficitFaces.two_upper_lt_one d ha y hy hmax hlam' hypos
          1 (hfree 1 h₁) ?_)
        intro j hj
        fin_cases j <;> simp_all
      · apply le_of_lt (DeficitFaces.one_upper_lt_one d ha y hy hmax hlam' hypos 0 h₀ ?_)
        intro j hj
        fin_cases j <;> simp_all
  · by_cases h₁ : y 1 = triCap d.beta 1
    · by_cases h₂ : y 2 = triCap d.beta 2
      · apply le_of_lt (DeficitFaces.two_upper_lt_one d ha y hy hmax hlam' hypos
          0 (hfree 0 h₀) ?_)
        intro j hj
        fin_cases j <;> simp_all
      · apply le_of_lt (DeficitFaces.one_upper_lt_one d ha y hy hmax hlam' hypos 1 h₁ ?_)
        intro j hj
        fin_cases j <;> simp_all
    · by_cases h₂ : y 2 = triCap d.beta 2
      · apply le_of_lt (DeficitFaces.one_upper_lt_one d ha y hy hmax hlam' hypos 2 h₂ ?_)
        intro j hj
        fin_cases j <;> simp_all
      · have hcrit : ∀ i, boxGradient d.beta y i = 0 := by
          intro i
          apply boxGradient_eq_zero_of_free d.beta y hy hmax i (hypos i)
          fin_cases i <;> simp_all
        exact le_trans (DeficitInterior.critical_value_le_constant d ha y hy hcrit)
          (le_of_lt interiorConstant_lt_one)

end DeficitBox
end ShieldsKazarinoff
