module

public import ShieldsKazarinoff.FinitePairs

/-!
# Pair sums on finite index sets

`pairSumOn` sums over the unordered pairs of a finite index set.
-/

@[expose] public section

noncomputable section
open Set Finset
open scoped BigOperators

namespace ShieldsKazarinoff.FiniteGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pairSum_add (f g : ι → ι → ℝ) :
    pairSum (fun i j => f i j + g i j) = pairSum f + pairSum g := by
  unfold pairSum
  have h (i j : ι) :
      (if i ≠ j then f i j + g i j else 0) =
        (if i ≠ j then f i j else 0) + (if i ≠ j then g i j else 0) := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, add_div]

lemma pairSum_sub (f g : ι → ι → ℝ) :
    pairSum (fun i j => f i j - g i j) = pairSum f - pairSum g := by
  unfold pairSum
  have h (i j : ι) :
      (if i ≠ j then f i j - g i j else 0) =
        (if i ≠ j then f i j else 0) - (if i ≠ j then g i j else 0) := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_sub_distrib, sub_div]

lemma pairSum_const_mul (c : ℝ) (f : ι → ι → ℝ) :
    pairSum (fun i j => c * f i j) = c * pairSum f := by
  unfold pairSum
  have h (i j : ι) :
      (if i ≠ j then c * f i j else 0) = c * (if i ≠ j then f i j else 0) := by
    split_ifs <;> ring
  simp_rw [h, ← Finset.mul_sum]
  ring

lemma pairSum_endpoint_sum (r : ι → ℝ) :
    pairSum (fun i j => r i + r j) =
      ((Fintype.card ι : ℝ) - 1) * ∑ i, r i := by
  have h := pairSum_endpoint_average r
  have heq : (fun i j => r i + r j) =
      (fun i j => (2 : ℝ) * ((r i + r j) / 2)) := by
    funext i j
    ring
  rw [heq, pairSum_const_mul, h]
  ring

lemma pairSum_const (c : ℝ) :
    pairSum (fun (_ _ : ι) => c) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) / 2 * c := by
  have h := pairSum_endpoint_average (fun _ : ι => c)
  calc
    _ = ((Fintype.card ι : ℝ) - 1) / 2 * ((Fintype.card ι : ℝ) * c) := by
      simpa only [add_self_div_two, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] using h
    _ = _ := by ring

def pairSumOn (S : Finset ι) (f : ι → ι → ℝ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then f i j else 0) / 2

@[simp] lemma pairSumOn_univ (f : ι → ι → ℝ) :
    pairSumOn univ f = pairSum f := rfl

lemma pairSumOn_eq_subtype (S : Finset ι) (f : ι → ι → ℝ) :
    pairSumOn S f = pairSum (fun (i j : S) => f i j) := by
  unfold pairSumOn pairSum
  congr 1
  symm
  calc
    (∑ i : S, ∑ j : S, if i ≠ j then f i j else 0) =
        ∑ i : S, ∑ j : S, if (i : ι) ≠ (j : ι) then f i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i : ι) = j
      · have h' : i = j := Subtype.ext h
        simp [h, h']
      · have h' : i ≠ j := fun e => h (congrArg Subtype.val e)
        simp [h, h']
    _ = ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then f i j else 0 := by
      simp_rw [← Finset.sum_attach S]
      rfl

lemma pairSumOn_mono (S : Finset ι) {f g : ι → ι → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤ g i j) :
    pairSumOn S f ≤ pairSumOn S g := by
  rw [pairSumOn_eq_subtype, pairSumOn_eq_subtype]
  apply pairSum_mono
  intro i j hij
  exact h i i.property j j.property (fun heq => hij (Subtype.ext heq))

lemma pairSumOn_lt (S : Finset ι) {f g : ι → ι → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤ g i j)
    (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S)
    (hij : i ≠ j) (hstrict : f i j < g i j) :
    pairSumOn S f < pairSumOn S g := by
  rw [pairSumOn_eq_subtype, pairSumOn_eq_subtype]
  refine pairSum_lt (ι := S)
    (fun a b hab => h a a.property b b.property (fun heq => hab (Subtype.ext heq)))
    ⟨i, hi⟩ ⟨j, hj⟩ ?_ hstrict
  exact fun heq => hij (congrArg Subtype.val heq)

lemma pairSumOn_endpoint_average (S : Finset ι) (r : ι → ℝ) :
    pairSumOn S (fun i j => (r i + r j) / 2) =
      ((S.card : ℝ) - 1) / 2 * ∑ i ∈ S, r i := by
  rw [pairSumOn_eq_subtype, pairSum_endpoint_average]
  simp only [Fintype.card_coe, Finset.sum_coe_sort]

lemma pairSum_eq_erase_of_zero (f : ι → ι → ℝ) (k : ι)
    (hrow : ∀ j, f k j = 0) (hcol : ∀ i, f i k = 0) :
    pairSum f = pairSumOn (univ.erase k) f := by
  unfold pairSum pairSumOn
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ k), hrow, hcol,
    ite_self, Finset.sum_const_zero, sub_zero]

lemma pairSum_castSucc_le {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf : ∀ i j, i ≠ j → 0 ≤ f i j) :
    pairSum (fun (i j : Fin n) => f i.castSucc j.castSucc) ≤ pairSum f := by
  have h₁ : 0 ≤ ∑ i : Fin n, f i.castSucc (Fin.last n) :=
    Finset.sum_nonneg (fun i _ => hf _ _ (Fin.castSucc_ne_last i))
  have h₂ : 0 ≤ ∑ j : Fin n, f (Fin.last n) j.castSucc :=
    Finset.sum_nonneg (fun j _ => hf _ _ (Ne.symm (Fin.castSucc_ne_last j)))
  have hlast (j : Fin n) : Fin.last n ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
  unfold pairSum
  simp_rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_inj, Fin.castSucc_ne_last,
    hlast, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, ite_false,
    add_zero, Finset.sum_add_distrib]
  linarith

end ShieldsKazarinoff.FiniteGeometry
