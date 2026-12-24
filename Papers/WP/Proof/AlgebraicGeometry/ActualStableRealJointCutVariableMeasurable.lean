import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariable

/-! Measurability for widths depending on the point and on the marked pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


open Set MeasureTheory
variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {ν : Measure X}

theorem varied_measurable {a : κ → ℝ} {μ : κ → X → ℝ} {δ : X → κ → ℝ}
    {w : X → ℝ} {Ω : X → Alt d 2} {A : X → κ → Alt d 2} {S : Set X}
    (hs : MeasurableSet S) (hm : ∀ i, Measurable (μ i)) (hd : ∀ i, Measurable (fun x => δ x i))
    (hw : Measurable w) (hΩ : AEStronglyMeasurable Ω (ν.restrict S))
    (hA : ∀ i, AEStronglyMeasurable (fun x => A x i)
      (ν.restrict (S ∩ μ i ⁻¹' Ico (a i / 2) (a i))))
    (hp : ∀ x ∈ S, ∀ i, 0 < δ x i ∧ δ x i ≤ a i / 2) :
    AEStronglyMeasurable (varied a μ δ w Ω A) (ν.restrict S) := by
  have he (i : κ) : Measurable (fun x => (a i - μ i x) / δ x i) :=
    (measurable_const.sub (hm i)).div (hd i)
  have hq : Measurable (fun x => mask a (δ x) μ x) := by
    apply Finset.measurable_prod
    intro i _
    have hc := ramp_smooth.continuous_deriv (by simp)
    exact measurable_const.sub (hc.measurable.comp (he i))
  let B := band a μ (fun _ => A)
  have hb (i) : AEStronglyMeasurable (fun x => B 0 x i) (ν.restrict S) := by
    let U := μ i ⁻¹' Ico (a i / 2) (a i)
    have hu : MeasurableSet U := hm i measurableSet_Ico
    have h : (fun x => B 0 x i) = U.indicator (fun x => A x i) := by
      funext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact ite_eq_left (show μ i x ∈ _ from hx)
      rw [indicator_of_notMem hx]
      exact ite_eq_right (show μ i x ∉ _ from hx)
    rw [h, aestronglyMeasurable_indicator_iff hu, Measure.restrict_restrict hu, inter_comm U]
    exact hA i
  have hc (i : κ) : Measurable (fun x => small a (δ x) μ x i) :=
    (hd i).min (measurable_const.max ((hd i).mul
      ((he i).mul (Real.smoothTransition.continuous.measurable.comp (he i)))))
  let f (x : X) := ∑ i, small a (δ x) μ x i • B 0 x i
  have hf : AEStronglyMeasurable f (ν.restrict S) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hc i).aestronglyMeasurable.smul (hb i)
  refine (hq.aestronglyMeasurable.mul (hw.aestronglyMeasurable.mul
    ((liouville_continuous d).comp_aestronglyMeasurable (hΩ.add hf)))).congr ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact (reduce_band a (δ x) μ (fun i => (hp x hx i).1) (fun i => (hp x hx i).2)
    (fun _ => w) (fun _ => Ω) (fun _ => A) 0 x).symm

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
