import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMoment

/-! Linearity of each tested coefficient in the normal covector. -/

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

theorem cap_bend_pair {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : k < d) (Q T : Alt d 2)
    (η : Alt d 1) (ξ ζ : E →L[ℝ] ℝ) (s r : ℝ) :
    bendCoeff Q T η (s • ξ + r • ζ) k =
      s * bendCoeff Q T η ξ k + r * bendCoeff Q T η ζ k := by
  have hu (A : Alt d 2) (θ : Alt d 1) :
      flux Q A θ (s • ξ + r • ζ) = s * flux Q A θ ξ + r * flux Q A θ ζ := by
    simpa only [boundaryFlux, add_sub_cancel_left, flux_smul] using
      boundary_add Q (Q + A) θ (s • ξ) (r • ζ)
  simp_rw [← probe_flux ha _ _ _ _ hk, hu]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cap_bend_probe {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : k < d)
    (Q T : Alt d 2) (η : Alt d 1) (ξ ζ : E →L[ℝ] ℝ) (w h u v : ℝ) :
    h * (w * (v * bendCoeff Q (-T) η ξ k)) +
        w * (u * bendCoeff Q (-T) η ζ k) -
      h * (u * (w * ∑ i : Fin d, probeWeight a k i *
        (liouville Q - liouville (Q - positiveNode a i • T)))) =
    ∑ i : Fin d, probeWeight a k i * (w *
      (flux Q (-(positiveNode a i • T)) (positiveNode a i • η)
        (h • v • ξ + u • ζ) +
        h * u * (liouville (Q + -(positiveNode a i • T)) - liouville Q))) := by
  have he := cap_bend_pair ha hk Q (-T) η ξ ζ (h * v) u
  rw [← probe_flux ha _ _ _ _ hk, ← smul_smul] at he
  trans w * (∑ i : Fin d, probeWeight a k i *
    flux Q (positiveNode a i • -T) (positiveNode a i • η) (h • v • ξ + u • ζ)) -
    h * (u * (w * ∑ i : Fin d, probeWeight a k i *
      (liouville Q - liouville (Q - positiveNode a i • T))))
  · rw [he]
    ring
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_neg, sub_eq_add_neg Q]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
