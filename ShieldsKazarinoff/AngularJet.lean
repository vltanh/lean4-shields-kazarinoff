import ShieldsKazarinoff.AngularBasic

/-! # Explicit second-order differentiation

`Jet2` records ordinary derivatives at zero together with differentiability
in a neighborhood. Its algebraic rules are proved from Mathlib's derivative
rules. They will be applied to the explicit normalized-shift formula, not
assumed of the angular energy. Uncompiled source draft.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace ShieldsKazarinoff.Angular

structure Jet2 (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  value : f 0 = a
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) c 0
  smooth : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t

namespace Jet2

lemma coefficients {f : ℝ → ℝ} {a b c A B C : ℝ}
    (hf : Jet2 f a b c) (ha : a = A) (hb : b = B) (hc : c = C) :
    Jet2 f A B C := by
  subst A; subst B; subst C
  exact hf

lemma const (a : ℝ) : Jet2 (fun _ : ℝ => a) a 0 0 := by
  refine ⟨rfl, hasDerivAt_const 0 a, ?_, ?_⟩
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact Eventually.of_forall fun t => differentiableAt_const a

lemma id : Jet2 (fun t : ℝ => t) 0 1 0 := by
  refine ⟨rfl, hasDerivAt_id 0, ?_, ?_⟩
  · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · exact Eventually.of_forall fun t => differentiableAt_id

lemma congr {f g : ℝ → ℝ} {a b c : ℝ} (h : Jet2 f a b c)
    (heq : f =ᶠ[𝓝 (0 : ℝ)] g) : Jet2 g a b c := by
  refine ⟨heq.eq_of_nhds.symm.trans h.value, h.first.congr_of_eventuallyEq heq.symm,
    h.second.congr_of_eventuallyEq heq.deriv.symm, ?_⟩
  filter_upwards [h.smooth, heq.eventuallyEq_nhds] with t ht he
  exact ht.congr_of_eventuallyEq he.symm

lemma add {f g : ℝ → ℝ} {a b c A B C : ℝ}
    (hf : Jet2 f a b c) (hg : Jet2 g A B C) :
    Jet2 (fun t => f t + g t) (a + A) (b + B) (c + C) := by
  have hderiv : deriv (fun t => f t + g t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => deriv f t + deriv g t) := by
    filter_upwards [hf.smooth, hg.smooth] with t ht hu
    exact deriv_add ht hu
  refine ⟨by rw [hf.value, hg.value], hf.first.add hg.first, ?_, ?_⟩
  · exact (hf.second.add hg.second).congr_of_eventuallyEq hderiv
  · filter_upwards [hf.smooth, hg.smooth] with t ht hu
    exact ht.add hu

lemma mul {f g : ℝ → ℝ} {a b c A B C : ℝ}
    (hf : Jet2 f a b c) (hg : Jet2 g A B C) :
    Jet2 (fun t => f t * g t) (a * A) (b * A + a * B)
      (c * A + 2 * b * B + a * C) := by
  have hderiv : deriv (fun t => f t * g t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => deriv f t * g t + f t * deriv g t) := by
    filter_upwards [hf.smooth, hg.smooth] with t ht hu
    exact deriv_mul ht hu
  refine ⟨by rw [hf.value, hg.value], ?_, ?_, ?_⟩
  · simpa only [hf.value, hg.value] using hf.first.mul hg.first
  · have hs := (hf.second.mul hg.first).add (hf.first.mul hg.second)
    rw [hf.value, hg.value, hf.first.deriv, hg.first.deriv] at hs
    have hc : c * A + b * B + (b * B + a * C) = c * A + 2 * b * B + a * C := by ring
    rw [hc] at hs
    exact hs.congr_of_eventuallyEq hderiv
  · filter_upwards [hf.smooth, hg.smooth] with t ht hu
    exact ht.mul hu

lemma const_mul {f : ℝ → ℝ} {a b c : ℝ} (k : ℝ) (hf : Jet2 f a b c) :
    Jet2 (fun t => k * f t) (k * a) (k * b) (k * c) := by
  simpa only [zero_mul, zero_add, mul_zero, add_zero] using (const k).mul hf

lemma quadratic (a b c : ℝ) :
    Jet2 (fun t : ℝ => a + b * t + c * t ^ 2) a b (2 * c) := by
  have h := ((const a).add (const_mul b id)).add (const_mul c (id.mul id))
  have hh : Jet2 (fun t : ℝ => a + b * t + c * (t * t)) a b (2 * c) := by
    convert h using 1 <;> ring
  simpa only [pow_two] using hh

lemma inv {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet2 f a b c) (ha : a ≠ 0) :
    Jet2 (fun t => (f t)⁻¹) a⁻¹ (-b / a ^ 2)
      (2 * b ^ 2 / a ^ 3 - c / a ^ 2) := by
  have hf0 : f 0 ≠ 0 := by rwa [hf.value]
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := hf.first.continuousAt.eventually_ne hf0
  have hderiv : deriv (fun t => (f t)⁻¹) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => -(deriv f t) / (f t) ^ 2) := by
    filter_upwards [hf.smooth, hne] with t ht hn
    simpa [neg_div] using deriv_inv'' ht hn
  refine ⟨by rw [hf.value], ?_, ?_, ?_⟩
  · simpa [hf.value, neg_div] using hf.first.inv hf0
  · have hs := hf.second.neg.div (hf.first.pow 2) (pow_ne_zero 2 hf0)
    rw [hf.value, hf.first.deriv] at hs
    have hcalc : (-c * a ^ 2 - -b * (2 * a ^ (2 - 1) * b)) / (a ^ 2) ^ 2 =
        2 * b ^ 2 / a ^ 3 - c / a ^ 2 := by
      norm_num
      field_simp [ha]
      ring
    convert hs.congr_of_eventuallyEq hderiv using 1
    field_simp [ha]
    ring
  · filter_upwards [hf.smooth, hne] with t ht hn
    exact ht.inv hn

lemma sqrt {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet2 f a b c) (ha : 0 < a) :
    Jet2 (fun t => Real.sqrt (f t)) (Real.sqrt a)
      (b / (2 * Real.sqrt a))
      (c / (2 * Real.sqrt a) - b ^ 2 / (4 * Real.sqrt a ^ 3)) := by
  have hf0 : f 0 ≠ 0 := by rw [hf.value]; exact ne_of_gt ha
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := hf.first.continuousAt.eventually_ne hf0
  have hsfirst := hf.first.sqrt hf0
  have hderiv : deriv (fun t => Real.sqrt (f t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => deriv f t / (2 * Real.sqrt (f t))) := by
    filter_upwards [hf.smooth, hne] with t ht hn
    exact deriv_sqrt ht hn
  have hsqrt : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  refine ⟨by rw [hf.value], by simpa only [hf.value] using hsfirst, ?_, ?_⟩
  · have hs := hf.second.div (hsfirst.const_mul 2) (by rw [hf.value]; positivity)
    rw [hf.value, hf.first.deriv] at hs
    apply (hs.congr_of_eventuallyEq hderiv).congr_deriv
    field_simp [hsqrt]
    ring
  · filter_upwards [hf.smooth, hne] with t ht hn
    exact ht.sqrt hn

lemma finite_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b c : ι → ℝ) (h : ∀ i ∈ s, Jet2 (f i) (a i) (b i) (c i)) :
    Jet2 (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i)
      (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
      have hj := h i (Finset.mem_insert_self i s)
      have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using hj.add hs

/-- A local maximum cannot have a positive second derivative. -/
lemma second_nonpos_of_localMax {f : ℝ → ℝ} {a b c : ℝ}
    (hf : Jet2 f a b c) (hm : IsLocalMax f 0) : c ≤ 0 := by
  by_contra hc
  have hcpos : 0 < c := lt_of_not_ge hc
  have hd0 : deriv f 0 = 0 := hm.deriv_eq_zero
  have hmin : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos
    (by simpa only [hf.second.deriv] using hcpos) hd0 hf.first.continuousAt
  have heq : f =ᶠ[𝓝 (0 : ℝ)] (fun _ => f 0) := by
    filter_upwards [hm, hmin] with t ht hu
    exact le_antisymm ht hu
  have hd : deriv f =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    simpa using heq.deriv
  have hdd := hd.deriv_eq
  rw [hf.second.deriv] at hdd
  simp at hdd
  linarith

end Jet2
end ShieldsKazarinoff.Angular
