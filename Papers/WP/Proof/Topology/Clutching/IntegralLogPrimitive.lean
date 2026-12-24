import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A genuine integral logarithm on a nonvanishing C1 path segment. No logarithm
or claimed integral identity is supplied as a hypothesis. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Analysis.WindingLogIntegral
open Set MeasureTheory intervalIntegral
open scoped Topology

/-- The actual interval integral, based at the initial endpoint. -/
def logPrimitive (h h' : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in 0..t, h' s / h s

@[simp] theorem logPrimitive_zero (h h' : ℝ → ℂ) : logPrimitive h h' 0 = 0 := by
  simp [logPrimitive]

variable {h h' : ℝ → ℂ}

theorem logDerivative_continuousOn
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) :
    ContinuousOn (fun t => h' t / h t) (Icc 0 1) := hc'.div hc hn

theorem logPrimitive_continuousOn
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) :
    ContinuousOn (logPrimitive h h') (Icc 0 1) := by
  have hi : IntervalIntegrable (fun t => h' t / h t) volume 0 1 :=
    (logDerivative_continuousOn hc hc' hn).intervalIntegrable_of_Icc zero_le_one
  change ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, h' s / h s) (Icc 0 1)
  have hh := continuousOn_primitive_interval' hi (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
  rw [uIcc_of_le zero_le_one] at hh
  exact hh

theorem logPrimitive_hasDerivAt
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (logPrimitive h h') (h' t / h t) t := by
  have hcont := logDerivative_continuousOn hc hc' hn
  have hI : Icc (0 : ℝ) t ⊆ Icc 0 1 := fun x hx => ⟨hx.1, hx.2.trans ht.2.le⟩
  have hi : IntervalIntegrable (fun s => h' s / h s) volume 0 t :=
    (hcont.mono hI).intervalIntegrable_of_Icc ht.1.le
  exact integral_hasDerivAt_right hi
    ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- The integrating-factor identity is proved from the actual derivative and FTC. -/
theorem exp_neg_logPrimitive_mul
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.exp (-logPrimitive h h' t) * h t = h 0 := by
  let g : ℝ → ℂ := fun s => Complex.exp (-logPrimitive h h' s) * h s
  have hg : ContinuousOn g (Icc 0 1) :=
    (Complex.continuous_exp.comp_continuousOn (logPrimitive_continuousOn hc hc' hn).neg).mul hc
  have hgd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g 0 s := by
    intro s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hh := ((logPrimitive_hasDerivAt hc hc' hn s hs1).neg.cexp).mul (hd s hs1)
    convert hh using 1
    field_simp [hn s (Ioo_subset_Icc_self hs1)]
    ring
  have hi := integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hg.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)) hgd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 t)
  have he : g t = g 0 := sub_eq_zero.mp (by simpa using hi.symm)
  simpa [g] using he

/-- The integral itself constructs a true continuous logarithm of h(t)/h(0). -/
theorem exp_logPrimitive
    (hc : ContinuousOn h (Icc 0 1)) (hc' : ContinuousOn h' (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.exp (logPrimitive h h' t) = h t / h 0 := by
  have he := exp_neg_logPrimitive_mul hc hc' hn hd t ht
  have hm := congrArg (fun z : ℂ => Complex.exp (logPrimitive h h' t) * z) he
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hm
  exact (eq_div_iff (hn 0 (left_mem_Icc.mpr zero_le_one))).mpr hm.symm

end WP.Analysis.WindingLogIntegral
