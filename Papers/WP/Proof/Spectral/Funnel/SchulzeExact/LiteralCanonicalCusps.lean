import Papers.WP.Proof.Spectral.Hecke.Group.DepthFourHorocycle
import Papers.WP.Proof.Spectral.Funnel.WaistBorel.Words

/-! The two original parabolic generators label distinct actual cusp
classes of the positive-waist quotient. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.FunnelCuffProof WP.V5.Spectral.HeckeIndexTwoProof
open WP.V5.Stage1.FunnelSmoothFamily

/-- The literal two parabolic cusp directions remain distinct modulo all
deck conjugacies and reversal of either primitive orientation. -/
theorem literal_canonical_parabolic_cusps_distinct (s : Waist) :
    let w := 2 * Real.cosh (s.val / 4)
    let hW := source_waist_parameter_gt_two s.val s.property
    originalACusp w hW ≠
      (Quotient.mk (parabolicCuspSetoid (actualFunnelGroup s))
        ⟨originalBElement w, originalB_primitive_parabolic w hW⟩ :
        ParabolicCuspClass (actualFunnelGroup s)) := by
  dsimp only
  let w := 2 * Real.cosh (s.val / 4)
  have hW : 2 < w := source_waist_parameter_gt_two s.val s.property
  let Γ := actualFunnelGroup s
  let : DiscreteTopology Γ := twoParabolicSLGroup_discrete w hW
  let : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free w hW
  let e := wordEquiv s
  let φ : Γ →* Multiplicative ℤ := (exponentSum true).comp e.symm.toMonoidHom
  have hA : e (FreeGroup.of true) = originalAElement w := by
    apply Subtype.ext
    change sourceHom w (FreeGroup.of true) = parabolicA w
    rw [show sourceHom w = FreeGroup.lift (sourceGenerator w) from rfl, FreeGroup.lift_apply_of]
    rfl
  have hB : e (FreeGroup.of false) = originalBElement w := by
    apply Subtype.ext
    change sourceHom w (FreeGroup.of false) = parabolicB w
    rw [show sourceHom w = FreeGroup.lift (sourceGenerator w) from rfl, FreeGroup.lift_apply_of]
    rfl
  have hφA : φ (originalAElement w) = Multiplicative.ofAdd 1 := by
    rw [← hA]
    change exponentSum true (e.symm (e (FreeGroup.of true))) = _
    rw [e.symm_apply_apply]
    simp [exponentSum]
  have hφB : φ (originalBElement w) = 1 := by
    rw [← hB]
    change exponentSum true (e.symm (e (FreeGroup.of false))) = _
    rw [e.symm_apply_apply]
    simp [exponentSum]
  let gA : Γ := originalAElement w
  let gB : Γ := originalBElement w
  intro hEq
  obtain ⟨g, h | h⟩ := (parabolicCuspClass_eq_iff Γ
    ⟨originalAElement w, originalA_primitive_parabolic w hW⟩
    ⟨originalBElement w, originalB_primitive_parabolic w hW⟩).mp hEq
  · have h' : φ (originalBElement w) =
        φ g * φ (originalAElement w) * (φ g)⁻¹ := by
      change gB = g * gA * g⁻¹ at h
      simpa only [map_mul,map_inv] using congrArg φ h
    rw [hφB, mul_comm (φ g), mul_assoc, mul_inv_cancel, mul_one, hφA] at h'
    have := congrArg Multiplicative.toAdd h'
    norm_num at this
  · have h' : φ (originalBElement w) =
        φ g * (φ (originalAElement w))⁻¹ * (φ g)⁻¹ := by
      change gB = g * gA⁻¹ * g⁻¹ at h
      simpa only [map_mul,map_inv] using congrArg φ h
    rw [hφB, mul_comm (φ g), mul_assoc, mul_inv_cancel, mul_one, hφA] at h'
    have := congrArg Multiplicative.toAdd h'
    norm_num at this

end WP.V5.Spectral.SchulzeExact
