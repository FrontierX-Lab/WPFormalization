import Papers.WP.Proof.JT.StringStatement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! The defect-weighted series with actual zero-boundary WP total masses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.JT

open Set WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

set_option maxHeartbeats 1200000 in
-- Match the cusp slice and the shifted intersections of the same geometric realization.
/-- The closed real branch, the formal series coefficient by coefficient and
the sum inside the convergence disk. The empty marking list is included. -/
theorem actual_string_normalization :
    (∀ Y weight : ℝ, stringBesselEnergy (edgeEnergy Y) + weight = 0 ↔ XR Y = 2*Real.pi^2*weight) ∧
    (∀ weight : ℝ, 0 ≤ weight → 2*Real.pi^2*weight ≤ xCritical →
      inverseY (2*Real.pi^2*weight) ∈ Icc 0 y₀ ∧
      stringBesselEnergy (edgeEnergy (inverseY (2*Real.pi^2*weight))) + weight = 0 ∧
      ∀ Y ∈ Icc 0 y₀, stringBesselEnergy (edgeEnergy Y) + weight = 0 →
        Y = inverseY (2*Real.pi^2*weight)) ∧
    edgeEnergy (inverseY 0) = 0 ∧
    ∀ g : ℕ, 2 ≤ g →
      (∀ n : ℕ, ∀ z : ℂ, (measuredCusp g n : ℂ)*z^n/(n.factorial : ℂ) =
        (2*(Real.pi : ℂ)^2)^(3*g-3) *
          ((shifted jointTheory g (List.replicate n 0) 0 : ℂ)/(n.factorial : ℂ) *
            (2*(Real.pi : ℂ)^2*z)^n)) ∧
      (∀ z : ℂ, ‖2*(Real.pi : ℂ)^2*z‖ < xCritical →
        HasSum (fun n : ℕ => (measuredCusp g n : ℂ)*z^n/(n.factorial : ℂ))
          ((2*(Real.pi : ℂ)^2)^(3*g-3) * Phi jointTheory g (2*(Real.pi : ℂ)^2*z))) ∧
      ∀ weight : ℝ, |2*Real.pi^2*weight| < xCritical →
        HasSum (fun n : ℕ => measuredCusp g n*weight^n/(n.factorial : ℝ))
          ((2*Real.pi^2)^(3*g-3) * (Phi jointTheory g (2*Real.pi^2*weight)).re) := by
  obtain ⟨he, hb, hz, hs⟩ := string_normalization jointTheory jointGeometry
  rw [← joint_identifier.2.2.2.2.2.1]
  refine ⟨he, hb, hz, fun g hg => ⟨?_, geometric_defect_amplitude_hasSum
    jointTheory jointGeometry g hg, hs g hg⟩⟩
  intro n z
  rw [Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n
    (by unfold Stable; omega)]
  exact defect_coefficient_scaling jointTheory g n hg z

end WP.JT
