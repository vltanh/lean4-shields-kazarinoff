module

public import ShieldsKazarinoff.MedianFaces

/-!
# Finite subset second moments

Inclusion counts for the finite average over indexed subsets follow from
the cardinalities of powersets of a prescribed size.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators RealInnerProductSpace

namespace ShieldsKazarinoff.Median

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype ι] in
lemma card_containing_one (S : Finset ι) (k : ℕ) (hk : 1 ≤ k)
    (i : ι) (hi : i ∈ S) :
    ((S.powersetCard k).filter (fun T => i ∈ T)).card =
      Nat.choose (S.card - 1) (k - 1) := by
  simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using
    Finset.card_filter_powersetCard_subset ({i} : Finset ι) S k
      (by simpa using hi) (by simpa using hk)

omit [Fintype ι] in
lemma card_containing_two (S : Finset ι) (k : ℕ) (hk : 2 ≤ k)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    ((S.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card =
      Nat.choose (S.card - 2) (k - 2) := by
  simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff, hij] using
    Finset.card_filter_powersetCard_subset ({i, j} : Finset ι) S k
      (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
      (by simpa [hij] using hk)

omit [Fintype ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma sum_over_subset_eq_indicator (S T : Finset ι) (hTS : T ⊆ S) (u : ι → E) :
    (∑ i ∈ T, u i) = ∑ i ∈ S, if i ∈ T then u i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun hi => ⟨hTS hi, hi⟩, fun hi => hi.2⟩

omit [Fintype ι] [FiniteDimensional ℝ E] in
lemma sum_powersetCard_sum (S : Finset ι) (k : ℕ) (hk : 1 ≤ k) (u : ι → E) :
    (∑ T ∈ S.powersetCard k, ∑ i ∈ T, u i) =
      (Nat.choose (S.card - 1) (k - 1) : ℝ) • ∑ i ∈ S, u i := by
  have heq : (∑ T ∈ S.powersetCard k, ∑ i ∈ T, u i) =
      ∑ T ∈ S.powersetCard k, ∑ i ∈ S, if i ∈ T then u i else 0 := by
    apply Finset.sum_congr rfl
    intro T hT
    exact sum_over_subset_eq_indicator S T (Finset.mem_powersetCard.mp hT).1 u
  rw [heq, Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter, Finset.sum_const, card_containing_one S k hk i hi,
    ← Nat.cast_smul_eq_nsmul ℝ]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
lemma norm_sum_sq (S : Finset ι) (u : ι → E) :
    ‖∑ i ∈ S, u i‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, ⟪u i, u j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

omit [Fintype ι] in
lemma double_sum_over_subset (S T : Finset ι) (hTS : T ⊆ S) (f : ι → ι → ℝ) :
    (∑ i ∈ T, ∑ j ∈ T, f i j) =
      ∑ i ∈ S, ∑ j ∈ S, if i ∈ T ∧ j ∈ T then f i j else 0 := by
  have hi := sum_over_subset_eq_indicator (E := ℝ) S T hTS (fun i => ∑ j ∈ T, f i j)
  rw [hi]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ T
  · simp only [hit, ite_true, true_and]
    exact sum_over_subset_eq_indicator (E := ℝ) S T hTS (f i)
  · simp [hit]

omit [FiniteDimensional ℝ E] in
lemma sum_powersetCard_norm_sq (S : Finset ι) (k : ℕ) (hk : 2 ≤ k) (u : ι → E) :
    (∑ T ∈ S.powersetCard k, ‖∑ i ∈ T, u i‖ ^ 2) =
      (Nat.choose (S.card - 2) (k - 2) : ℝ) * ‖∑ i ∈ S, u i‖ ^ 2 +
      ((Nat.choose (S.card - 1) (k - 1) : ℝ) -
        (Nat.choose (S.card - 2) (k - 2) : ℝ)) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
  let A : ℝ := Nat.choose (S.card - 1) (k - 1)
  let B : ℝ := Nat.choose (S.card - 2) (k - 2)
  have hexpand : (∑ T ∈ S.powersetCard k, ‖∑ i ∈ T, u i‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S,
        ∑ T ∈ S.powersetCard k, if i ∈ T ∧ j ∈ T then ⟪u i, u j⟫ else 0 := by
    calc
      _ = ∑ T ∈ S.powersetCard k, ∑ i ∈ S, ∑ j ∈ S,
          if i ∈ T ∧ j ∈ T then ⟪u i, u j⟫ else 0 := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [norm_sum_sq]
        exact double_sum_over_subset S T (Finset.mem_powersetCard.mp hT).1 _
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  have hcount (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      (∑ T ∈ S.powersetCard k, if i ∈ T ∧ j ∈ T then ⟪u i, u j⟫ else 0) =
      B * ⟪u i, u j⟫ + if i = j then (A - B) * ‖u i‖ ^ 2 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp only [and_self, card_containing_one S k (by omega) i hi,
        ite_true, real_inner_self_eq_norm_sq]
      dsimp [A]
      ring
    · rw [card_containing_two S k hk i j hi hj hij, ite_eq_right hij, add_zero]
  rw [hexpand]
  have hdiag (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, if i = j then (A - B) * ‖u i‖ ^ 2 else 0) =
      (A - B) * ‖u i‖ ^ 2 := by simp [hi]
  calc
    _ = ∑ i ∈ S, (B * (∑ j ∈ S, ⟪u i, u j⟫) + (A - B) * ‖u i‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_congr rfl (fun j hj => hcount i j hi hj),
        Finset.sum_add_distrib, ← Finset.mul_sum, hdiag i hi]
    _ = B * (∑ i ∈ S, ∑ j ∈ S, ⟪u i, u j⟫) +
          (A - B) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [← norm_sum_sq]

omit [Fintype ι] [DecidableEq ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma sum_powersetCard_one_norm_sq (S : Finset ι) (u : ι → E) :
    (∑ T ∈ S.powersetCard 1, ‖∑ i ∈ T, u i‖ ^ 2) = ∑ i ∈ S, ‖u i‖ ^ 2 := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

/-- Positive-degree binomial incidence relation, cast into the reals. -/
lemma choose_incidence (L k : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    (L : ℝ) * (Nat.choose (L - 1) (k - 1) : ℝ) =
      (k : ℝ) * (Nat.choose L k : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (L - 1) (k - 1)
  rw [Nat.sub_add_cancel hL, Nat.sub_add_cancel hk] at h
  exact_mod_cast (by simpa only [Nat.mul_comm] using h)

lemma samples_containing_sum (m : ℕ) (hm : 1 ≤ m) (i : ι)
    (f : Finset ι → ℝ) :
    (∑ S ∈ (Finset.univ.powersetCard m).filter (fun S : Finset ι => i ∈ S), f S) =
      ∑ T ∈ (Finset.univ.erase i).powersetCard (m - 1), f (insert i T) := by
  classical
  apply Finset.sum_bij (fun S _ => S.erase i)
  · intro S hS
    obtain ⟨hS, hi⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem hi, hcard]
  · intro S hS T hT heq
    have hiS := (Finset.mem_filter.mp hS).2
    have hiT := (Finset.mem_filter.mp hT).2
    calc
      S = insert i (S.erase i) := (Finset.insert_erase hiS).symm
      _ = insert i (T.erase i) := by rw [heq]
      _ = T := Finset.insert_erase hiT
  · intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert i T, ?_, by simp [hiT]⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp⟩
    rw [Finset.card_insert_of_notMem hiT, hcard]
    omega
  · intro S hS
    rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]

/-- The exact conditional second-moment bound used by the median hierarchy. -/
theorem conditional_norm_sq_bound (u : ι → E)
    (hu : ∀ j, ‖u j‖ ≤ 1) (hbal : (∑ j, u j) = 0)
    (hN : 3 ≤ Fintype.card ι) (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (i : ι) (hui : ‖u i‖ = 1) :
    (∑ S ∈ (Finset.univ.powersetCard m).filter (fun S : Finset ι => i ∈ S),
        ‖∑ j ∈ S, u j‖ ^ 2) ≤
      (Nat.choose (Fintype.card ι - 1) (m - 1) : ℝ) *
        ((m : ℝ) * ((Fintype.card ι : ℝ) - m) / ((Fintype.card ι : ℝ) - 1)) := by
  classical
  let S : Finset ι := Finset.univ.erase i
  let L : ℕ := Fintype.card ι - 1
  let k : ℕ := m - 1
  let C : ℝ := Nat.choose L k
  let A : ℝ := Nat.choose (L - 1) (k - 1)
  have hScard : S.card = L := by simp [S, L]
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkL : k < L := by dsimp [k, L]; omega
  have hLreal : (L : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    dsimp [L]
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hkreal : (k : ℝ) = (m : ℝ) - 1 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hsum : (∑ j ∈ S, u j) = -u i := by
    have h := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
    rw [hbal] at h
    exact eq_neg_of_add_eq_zero_left h
  have hsumSq : (∑ j ∈ S, ‖u j‖ ^ 2) ≤ (L : ℝ) := by
    calc
      _ ≤ ∑ j ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [hu j, norm_nonneg (u j)]
      _ = L := by simp [hScard]
  have hsumU : (∑ T ∈ S.powersetCard k, ∑ j ∈ T, u j) = A • (-u i) := by
    rw [sum_powersetCard_sum S k hk, hScard, hsum]
  have hinc : (L : ℝ) * A = (k : ℝ) * C := choose_incidence L k (by omega) hk
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  rw [samples_containing_sum m (by omega) i]
  have hexpand : (∑ T ∈ S.powersetCard k, ‖∑ j ∈ insert i T, u j‖ ^ 2) =
      C - 2 * A + ∑ T ∈ S.powersetCard k, ‖∑ j ∈ T, u j‖ ^ 2 := by
    have hpoint (T : Finset ι) (hT : T ∈ S.powersetCard k) :
        ‖∑ j ∈ insert i T, u j‖ ^ 2 =
          1 + 2 * ⟪u i, ∑ j ∈ T, u j⟫ + ‖∑ j ∈ T, u j‖ ^ 2 := by
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
      rw [Finset.sum_insert hiT, norm_add_sq_real, hui]
      ring
    rw [Finset.sum_congr rfl hpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, hScard, mul_one, ← Finset.mul_sum, ← inner_sum,
      hsumU, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, hui, one_pow]
    dsimp [C]
    ring
  change (∑ T ∈ S.powersetCard k, ‖∑ j ∈ insert i T, u j‖ ^ 2) ≤ _
  rw [hexpand]
  have htarget : C * ((m : ℝ) * ((Fintype.card ι : ℝ) - m) /
      ((Fintype.card ι : ℝ) - 1)) = C + ((L : ℝ) - k - 1) * A := by
    have hscaled := congrArg (fun t : ℝ => t * ((L : ℝ) - k - 1)) hinc
    rw [← hLreal, show (m : ℝ) = (k : ℝ) + 1 by linarith,
      show (Fintype.card ι : ℝ) = (L : ℝ) + 1 by linarith]
    field_simp [show (L : ℝ) ≠ 0 by
      have h : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      exact ne_of_gt h]
    nlinarith only [hscaled]
  change C - 2 * A + _ ≤ C * _
  rw [htarget]
  by_cases hk1 : k = 1
  · have hA1 : A = 1 := by simp [A, hk1]
    simp only [hk1, sum_powersetCard_one_norm_sq, hA1]
    norm_num
    linarith
  · have hk2 : 2 ≤ k := by omega
    let B : ℝ := Nat.choose (L - 2) (k - 2)
    have hsecond : ((L : ℝ) - 1) * B = ((k : ℝ) - 1) * A := by
      have h := choose_incidence (L - 1) (k - 1) (by omega) (by omega)
      simpa [A, B, Nat.sub_sub, Nat.cast_sub (by omega : 1 ≤ L),
        Nat.cast_sub (by omega : 1 ≤ k)] using h
    have hAB : 0 ≤ A - B := by
      have hprod : 0 ≤ A * ((L : ℝ) - k) := by
        apply mul_nonneg hA
        have h : (k : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt hkL
        linarith
      have hmul : 0 ≤ ((L : ℝ) - 1) * (A - B) := by nlinarith only [hprod, hsecond]
      apply nonneg_of_mul_nonneg_right hmul
      have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    rw [sum_powersetCard_norm_sq S k hk2, hScard, hsum, norm_neg, hui]
    change C - 2 * A + (B * 1 ^ 2 + (A - B) * (∑ j ∈ S, ‖u j‖ ^ 2)) ≤ _
    have hmul := mul_le_mul_of_nonneg_left hsumSq hAB
    nlinarith only [hmul, hsecond]

/-- Cauchy--Schwarz converts the conditional second moment into the
conditional first moment. The unit-length hypothesis is needed only at
the distinguished index. -/
theorem conditional_norm_bound (u : ι → E)
    (hu : ∀ j, ‖u j‖ ≤ 1) (hbal : (∑ j, u j) = 0)
    (hN : 3 ≤ Fintype.card ι) (m : ℕ) (hm : 2 ≤ m) (hmN : m < Fintype.card ι)
    (i : ι) (hui : ‖u i‖ = 1) :
    (∑ S ∈ (Finset.univ.powersetCard m).filter (fun S : Finset ι => i ∈ S),
        ‖∑ j ∈ S, u j‖) ≤
      (Nat.choose (Fintype.card ι - 1) (m - 1) : ℝ) *
        Real.sqrt ((m : ℝ) * ((Fintype.card ι : ℝ) - m) /
          ((Fintype.card ι : ℝ) - 1)) := by
  classical
  let F : Finset (Finset ι) :=
    (Finset.univ.powersetCard m).filter (fun S : Finset ι => i ∈ S)
  let K : ℝ := Nat.choose (Fintype.card ι - 1) (m - 1)
  let b : ℝ := (m : ℝ) * ((Fintype.card ι : ℝ) - m) /
    ((Fintype.card ι : ℝ) - 1)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hb : 0 ≤ b := by
    have hNr : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    have hmNr : (m : ℝ) < Fintype.card ι := by exact_mod_cast hmN
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have hcard : (F.card : ℝ) = K := by
    dsimp [F, K]
    rw [card_containing_one Finset.univ m (by omega) i (Finset.mem_univ i)]
    simp
  have hCS : (∑ S ∈ F, ‖∑ j ∈ S, u j‖) ^ 2 ≤
      K * (∑ S ∈ F, ‖∑ j ∈ S, u j‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ))
      (fun S => ‖∑ j ∈ S, u j‖)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard] using h
  have hsecond : (∑ S ∈ F, ‖∑ j ∈ S, u j‖ ^ 2) ≤ K * b :=
    conditional_norm_sq_bound u hu hbal hN m hm hmN i hui
  have hmul := mul_le_mul_of_nonneg_left hsecond hK
  have hroot := Real.sq_sqrt hb
  have hsq : (∑ S ∈ F, ‖∑ j ∈ S, u j‖) ^ 2 ≤
      (K * Real.sqrt b) ^ 2 := by
    calc
      _ ≤ K * (∑ S ∈ F, ‖∑ j ∈ S, u j‖ ^ 2) := hCS
      _ ≤ K * (K * b) := hmul
      _ = _ := by rw [mul_pow, hroot]; ring
  exact (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg hK (Real.sqrt_nonneg _))).mp hsq

end ShieldsKazarinoff.Median
