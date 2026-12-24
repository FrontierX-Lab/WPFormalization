import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedCriterion

/-! Integrate a joint test on the only retained child, keeping its indicator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

variable (Z : Fin 1 → Fixed)

theorem twist_test (x : PositiveLengths 1)
    (shift : groups Z → labels Z → Fin 1 → ℝ)
    (w : twists Z 1 → ℝ≥0∞) (hw : Measurable w)
    (b : (Z 0).Q → ℝ≥0∞) (hb : Measurable b)
    (h : ∀ t y, (∑' a : groups Z, ∑' n : Fin 1 → ℤ,
      w (shift a y + physicalTwistPeriodVector x n + t, a • y)) = b ((Z 0).proj (y 0))) :
    (∫⁻ z, w z ∂input Z 1) = (∫⁻ q, b q ∂(Z 0).ν) * ENNReal.ofReal (x.val 0) := by
  let pr (y : labels Z) : targets Z := fun i => (Z i).proj (y i)
  have hp : Measurable pr := measurable_pi_iff.mpr fun i =>
    (Z i).measurable_proj.comp (measurable_pi_apply i)
  choose u hu hu' using fun i => (Z i).section_exists
  let s (q : targets Z) : labels Z := fun i => u i (q i)
  have hs : Measurable s := measurable_pi_iff.mpr fun i => (hu i).comp (measurable_pi_apply i)
  have hr : RightInverse s pr := fun y => funext fun i => hu' i (y i)
  have ho (y z : labels Z) : pr y = pr z ↔ ∃ a : groups Z, a • y = z := by
    constructor
    · intro he
      choose a ha using fun i => ((Z i).orbit (y i) (z i)).mp (congrFun he i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => ((Z i).orbit _ _).mpr ⟨a i, rfl⟩
  let μ := Measure.pi (fun i => (Z i).μ)
  let ν := Measure.pi (fun i => (Z i).ν)
  have hm (a : groups Z) : MeasurePreserving (fun y : labels Z => a • y) μ μ :=
    measurePreserving_pi _ _ fun i => (Z i).preserving (a i)
  let C := measuredOrbitCharts_pi (fun i => (Z i).μ) (fun i => (Z i).ν)
    (fun i => (Z i).proj) (fun i => (Z i).measurable_proj) (fun i => (Z i).measured)
  let J (y : labels Z) := ∫⁻ t : Fin 1 → ℝ, w (t, y)
  have hJ : Measurable J := hw.lintegral_prod_left'
  rw [input, lintegral_prod_symm' _ hw,
    ← measuredOrbitCharts_lintegral_group_sum μ ν pr s hp hs hr ho hm C J hJ]
  have he (y : labels Z) : (∑' a : groups Z, J (a • y)) =
      b ((Z 0).proj (y 0)) * volume (physicalTwistBox x) := by
    let U (a : groups Z) (t : Fin 1 → ℝ) :=
      ∑' n : Fin 1 → ℤ, w (shift a y + physicalTwistPeriodVector x n + t, a • y)
    have hU (a : groups Z) : Measurable (U a) := Measurable.tsum fun _ =>
      hw.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    have e (a : groups Z) : J (a • y) = ∫⁻ t in physicalTwistBox x, U a t :=
      (lintegral_physicalTwistBox_periodic_sum x (shift a y) (fun t => w (t, a • y))
        (hw.comp measurable_prodMk_right)).symm
    simp_rw [e]
    rw [← lintegral_tsum fun a => (hU a).aemeasurable]
    simp only [U,h,lintegral_const,Measure.restrict_apply_univ]
  simp only [he,show ∀ q, (Z 0).proj (s q 0) = q 0 from fun q => hu' 0 _,
    volume_physicalTwistBox,Fin.prod_univ_one]
  have hv : MeasurePreserving (eval 0) ν (Z 0).ν := by
    refine ⟨measurable_pi_apply 0,?_⟩
    unfold ν
    rw [Measure.pi_map_eval]
    simp [Finset.univ_unique]
  have heval : Measurable (fun q : targets Z => b (q 0)) := hb.comp hv.measurable
  rw [lintegral_mul_const _ heval,← hv.lintegral_comp hb]

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
