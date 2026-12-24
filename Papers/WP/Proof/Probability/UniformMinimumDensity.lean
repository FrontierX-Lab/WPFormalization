import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! The common exterior-tail minimum in the Curien–Le Gall lifetime
comparison is the minimum of two independent uniform heights. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.Probability.Wiener

private theorem map_min_prod (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (μ.prod ν).map (fun p : ℝ × ℝ => min p.1 p.2) =
      μ.withDensity (fun x => ν (Ici x)) + ν.withDensity (fun y => μ (Ioi y)) := by
  let m (p : ℝ × ℝ) := min p.1 p.2
  have hm : Measurable m := measurable_fst.min measurable_snd
  refine Measure.ext fun E hE => ?_
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ E ∧ p.1 ≤ p.2}
  let V : Set (ℝ × ℝ) := {p | p.2 ∈ E ∧ p.2 < p.1}
  have hU : MeasurableSet U := (measurable_fst hE).inter
    (measurableSet_le measurable_fst measurable_snd)
  have hV : MeasurableSet V := (measurable_snd hE).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have hDisj : Disjoint U V := disjoint_left.mpr fun _ hp hq => not_lt_of_ge hp.2 hq.2
  have hSplit : m ⁻¹' E = U ∪ V := by
    ext p
    change min p.1 p.2 ∈ E ↔ (p.1 ∈ E ∧ p.1 ≤ p.2) ∨ (p.2 ∈ E ∧ p.2 < p.1)
    rcases le_or_gt p.1 p.2 with h | h
    · simp [h, not_lt_of_ge h]
    · simp [min_eq_right h.le, h, not_le_of_gt h]
  have hLeft : (μ.prod ν) U = μ.withDensity (fun x => ν (Ici x)) E := by
    rw [Measure.prod_apply hU, withDensity_apply _ hE, ← lintegral_indicator hE]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      congr 1
      ext y
      simp [U, hx]
    · rw [indicator_of_notMem hx]
      have h : Prod.mk x ⁻¹' U = ∅ := by ext y; simp [U,hx]
      rw [h,measure_empty]
  have hRight : (μ.prod ν) V = ν.withDensity (fun y => μ (Ioi y)) E := by
    rw [Measure.prod_apply_symm hV, withDensity_apply _ hE, ← lintegral_indicator hE]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      congr 1
      ext x
      simp [V,hy]
    · rw [indicator_of_notMem hy]
      have h : (fun x => (x,y)) ⁻¹' V = ∅ := by ext x; simp [V,hy]
      rw [h,measure_empty]
  rw [Measure.map_apply hm hE, hSplit, measure_union hDisj hV,
    Measure.add_apply, hLeft, hRight]

private def uniformInterval (x : ℝ) : Measure ℝ :=
  (ENNReal.ofReal x)⁻¹ • volume.restrict (Icc 0 x)

private theorem uniformInterval_sigmaFinite (x : ℝ) (hx : 0 < x) :
    IsFiniteMeasure (uniformInterval x) := by
  constructor
  rw [uniformInterval, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
  exact ENNReal.one_lt_top

private theorem uniformInterval_tail (a z : ℝ) (hz : 0 ≤ z) :
    uniformInterval a (Ici z) = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (a-z) := by
  have hEq : Ici z ∩ Icc 0 a = Icc z a := by
    ext u
    exact ⟨fun hu => ⟨hu.1,hu.2.2⟩, fun hu => ⟨hu.1,hz.trans hu.1,hu.2⟩⟩
  rw [uniformInterval, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ici, hEq, Real.volume_Icc]

private theorem uniformInterval_tail_open (a z : ℝ) :
    uniformInterval a (Ioi z) = uniformInterval a (Ici z) := by
  unfold uniformInterval
  rw [Measure.smul_apply, Measure.smul_apply,
    measure_congr (Ioi_ae_eq_Ici (μ := volume.restrict (Icc 0 a)))]

private theorem uniformInterval_withDensity_tail (x y : ℝ) (hx : 0 < x) :
    (uniformInterval x).withDensity (fun z => uniformInterval y (Ici z)) =
      volume.withDensity ((Icc 0 (min x y)).indicator (fun z =>
        ((ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal y)⁻¹) * ENNReal.ofReal (y-z))) := by
  let c := (ENNReal.ofReal x)⁻¹
  let f (z : ℝ) := uniformInterval y (Ici z)
  have hFin : c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hx).ne'
  change (c • volume.restrict (Icc 0 x)).withDensity f = _
  rw [withDensity_smul_measure, ← withDensity_smul' _ _ hFin, ← withDensity_indicator measurableSet_Icc]
  apply withDensity_congr_ae
  apply ae_of_all
  intro z
  rcases le_or_gt z (min x y) with hz | hz
  · by_cases h0 : 0 ≤ z
    · have hyes : z ∈ Icc 0 (min x y) := ⟨h0,hz⟩
      have hxz : z ∈ Icc 0 x := ⟨h0,hz.trans (min_le_left _ _)⟩
      rw [indicator_of_mem hyes, indicator_of_mem hxz]
      change c * f z = (c * (ENNReal.ofReal y)⁻¹) * ENNReal.ofReal (y-z)
      rw [show f z = _ from uniformInterval_tail y z h0, mul_assoc]
    · have hL : z ∉ Icc 0 x := fun h => h0 h.1
      have hR : z ∉ Icc 0 (min x y) := fun h => h0 h.1
      rw [indicator_of_notMem hL, indicator_of_notMem hR]
  · have hno : z ∉ Icc 0 (min x y) := fun h => hz.not_ge h.2
    rw [indicator_of_notMem hno]
    by_cases h : z ∈ Icc 0 x
    · rw [indicator_of_mem h]
      have hy : y < z := lt_of_not_ge (fun hy => hno ⟨h.1,le_min h.2 hy⟩)
      change c * f z = 0
      rw [show f z = _ from uniformInterval_tail y z h.1,
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hy.le), mul_zero, mul_zero]
    · rw [indicator_of_notMem h]

/-- The exact density of the smaller of two independent uniform draws
on the nonnegative intervals with end heights x and y. -/
theorem map_min_independent_uniformIntervals (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (((ENNReal.ofReal x)⁻¹ • volume.restrict (Icc 0 x)).prod
      ((ENNReal.ofReal y)⁻¹ • volume.restrict (Icc 0 y))).map (fun p : ℝ × ℝ => min p.1 p.2) =
      volume.withDensity ((Ioo 0 (min x y)).indicator (fun z =>
        ENNReal.ofReal ((x+y-2*z)/(x*y)))) := by
  let f (z : ℝ) := ((ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal y)⁻¹) * ENNReal.ofReal (y-z)
  let g (z : ℝ) := ((ENNReal.ofReal y)⁻¹ * (ENNReal.ofReal x)⁻¹) * ENNReal.ofReal (x-z)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsFiniteMeasure (uniformInterval x) := uniformInterval_sigmaFinite x hx
  let _ : IsFiniteMeasure (uniformInterval y) := uniformInterval_sigmaFinite y hy
  change ((uniformInterval x).prod (uniformInterval y)).map
    (fun p : ℝ × ℝ => min p.1 p.2) = _
  rw [map_min_prod, show (fun z => uniformInterval x (Ioi z)) = fun z => uniformInterval x (Ici z) from
    funext (uniformInterval_tail_open x), uniformInterval_withDensity_tail x y hx,
    uniformInterval_withDensity_tail y x hy, min_comm y x,
    ← withDensity_add_left (hf.indicator measurableSet_Icc)]
  apply withDensity_congr_ae
  filter_upwards [(Ioo_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := min x y))] with z hz
  by_cases h : z ∈ Icc 0 (min x y)
  · rw [Pi.add_apply, indicator_of_mem h, indicator_of_mem h, indicator_of_mem (hz.mpr h)]
    change f z + g z = _
    have h₁ : 0 ≤ x-z := sub_nonneg.mpr (h.2.trans (min_le_left _ _))
    have h₂ : 0 ≤ y-z := sub_nonneg.mpr (h.2.trans (min_le_right _ _))
    unfold f g
    rw [mul_comm (ENNReal.ofReal y)⁻¹ (ENNReal.ofReal x)⁻¹, ← mul_add,
      ← ENNReal.ofReal_add h₂ h₁, ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hx.le,
      mul_comm]
    change ENNReal.ofReal (y-z+(x-z)) / ENNReal.ofReal (x*y) = _
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hx hy)]
    congr 1
    ring
  · simp only [Pi.add_apply, indicator_of_notMem h, zero_add,
      indicator_of_notMem (fun h' => h (hz.mp h'))]

end WP.Probability.Wiener
