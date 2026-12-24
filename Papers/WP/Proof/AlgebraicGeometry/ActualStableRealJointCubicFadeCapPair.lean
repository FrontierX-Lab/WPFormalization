import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapProbe

/-! Expand a product derivative in the linear curvature term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d

variable {U : Set (RealModel d)} {Q T : RealModel d → Alt d 2}
    {η : RealModel d → Alt d 1} {w : RealModel d → ℝ}

theorem chart_bend_pair {a : ℝ} (ha : 0 < a) (hd : 1 < d) (Q T : Alt d 2) (η : Alt d 1)
    (ξ ζ : E →L[ℝ] ℝ) (s r : ℝ) :
    bendLinear Q η (s • ξ + r • ζ) T =
      s * bendLinear Q η ξ T + r * bendLinear Q η ζ T := by
  have hu (A : Alt d 2) (θ : Alt d 1) :
      flux Q A θ (s • ξ + r • ζ) = s * flux Q A θ ξ + r * flux Q A θ ζ := by
    simpa only [boundaryFlux, add_sub_cancel_left, flux_smul] using
      boundary_add Q (Q + A) θ (s • ξ) (r • ζ)
  simp_rw [← bendCoeff_one, ← probe_flux ha _ _ _ _ hd, hu]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem chart_tail_test (hw : Test w U) {χ f : E → ℝ}
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)
    (hχ : ∀ y ∈ U, χ =ᶠ[𝓝 y] fun z => 1 - f z) :
    Test (w * χ) U ∧ ∀ y, fderiv ℝ (w * χ) y =
      χ y • fderiv ℝ w y + (-w y) • fderiv ℝ f y := by
  have hs : tsupport (w * χ) ⊆ tsupport w := tsupport_mul_subset_left
  refine ⟨⟨contDiff_iff_contDiffAt.mpr ?_, hw.2.1.mul_right, hs.trans hw.2.2⟩, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport w
    · have hu := hw.2.2 hy
      exact hw.1.contDiffAt.mul
        ((contDiffAt_const.sub (hf y hu)).congr_of_eventuallyEq (hχ y hu))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hz => hy (hs hz)))
  intro y
  by_cases hy : y ∈ tsupport w
  · have hu := hw.2.2 hy
    have hc : ContDiffAt ℝ ∞ χ y :=
      (contDiffAt_const.sub (hf y hu)).congr_of_eventuallyEq (hχ y hu)
    rw [fderiv_mul (hw.1.differentiable (by simp) y) (hc.differentiableAt (by simp)),
      (hχ y hu).fderiv_eq, fderiv_const_sub, neg_smul, smul_neg, add_comm]
  have hz : w y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
  rw [fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport (w * χ) from fun h => hy (hs h)),
    fderiv_of_notMem_tsupport ℝ hy, hz, neg_zero, zero_smul, smul_zero, zero_add]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
