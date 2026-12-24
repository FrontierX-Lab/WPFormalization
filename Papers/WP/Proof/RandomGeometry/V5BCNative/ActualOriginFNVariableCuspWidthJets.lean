import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuspJetsFromHolonomy

/-! The physical decorated cusp rows can be differentiated even when
their widths vary with the original choice of retained decoration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology
open Filter
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

namespace WP.V5.Brownian.BC

/-- A varying trace-two parabolic word gives the pole jet and the actual
decorated lower-row jet, including the change of physical cusp width. -/
theorem actual_origin_fn_cusp_jets_of_varying_projective_width
    (A M : ℝ → SL(2, ℝ)) (q : ℝ → ℝ) (da dc dq : ℝ)
    (hq : q 0 ≠ 0) (hA : A 0 1 0 ≠ 0)
    (hM : ∀ᶠ t in 𝓝 0, M t 1 0 ≠ 0)
    (hTrace : ∀ᶠ t in 𝓝 0, Matrix.trace (A t).val = 2)
    (hNorm : ∀ᶠ t in 𝓝 0,
      project (M t) * project (A t) * (project (M t))⁻¹ = project (unipotent (q t)))
    (ha : HasDerivAt (fun t => A t 0 0) da 0)
    (hc : HasDerivAt (fun t => A t 1 0) dc 0)
    (hWidth : HasDerivAt q dq 0) :
    HasDerivAt (fun t => actualOriginCuspRowPosition (M t))
      ((da * A 0 1 0 - (A 0 0 0 - 1) * dc) / (A 0 1 0) ^ 2) 0 ∧
    HasDerivAt (fun t => actualOriginCuspRowLogScale (M t))
      ((dc / A 0 1 0 - dq / q 0) / 2) 0 := by
  have hqNear : ∀ᶠ t in 𝓝 0, q t ≠ 0 := hWidth.continuousAt.eventually_ne hq
  have hRead : ∀ᶠ t in 𝓝 0,
      actualOriginCuspRowPosition (M t) = (A t 0 0-1) / A t 1 0 ∧
      actualOriginCuspRowLogScale (M t) =
        (Real.log |A t 1 0| - Real.log |q t|) / 2 := by
    filter_upwards [hM,hTrace,hNorm,hqNear] with t hm ht hn hqt
    exact actual_origin_fn_cusp_row_readouts_of_parabolic_lift (A t) (M t) (q t) hqt hm
      (actual_origin_parabolic_trace_two_lift_eq (A t) (M t) (q t) ht hn)
  constructor
  · have hP := (ha.sub_const 1).div hc hA
    exact hP.congr_of_eventuallyEq (hRead.mono fun _ h => h.1)
  · have hC := hc.log hA
    have hQ := hWidth.log hq
    have hAbsC : (fun t => Real.log |A t 1 0|) = fun t => Real.log (A t 1 0) := by
      funext t
      exact Real.log_abs _
    have hAbsQ : (fun t => Real.log |q t|) = fun t => Real.log (q t) := by
      funext t
      exact Real.log_abs _
    have hJet : HasDerivAt
        (fun t => (Real.log |A t 1 0| - Real.log |q t|) / 2)
        ((dc / A 0 1 0 - dq / q 0) / 2) 0 := by
      rw [show (fun t => (Real.log |A t 1 0| - Real.log |q t|) / 2) =
        (fun t => (Real.log (A t 1 0) - Real.log (q t)) / 2) by
          exact congrArg₂ (fun a b : ℝ → ℝ => fun t => (a t-b t) / 2) hAbsC hAbsQ]
      exact (hC.sub hQ).div_const 2
    exact hJet.congr_of_eventuallyEq (hRead.mono fun _ h => h.2)

end WP.V5.Brownian.BC
