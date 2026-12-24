import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeSourceSurjectivity
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspCore

/-! The same original native positive-length fiber is now related to the
literal actual parabolic core for EVERY original moduli point. Normal source
realization is explicit; no assertion for an arbitrary weak G/M is made. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.MarkedTwoCuspProof
open MeasureTheory WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {W0 : ClassicalWPSource B0}

/-- Actual native021-to-the-literal-source-core geometry, with all original
positive length, metric and FULL physical area retained. The point X is not
replaced by a freely chosen representative or a numerical mass-one model. -/
theorem native_two_cusp_actual_core (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i, 0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    letI := metricSpaceFromSpecification (sourceParabolicAtWaist (x 0) (hx 0))
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift
        (sourceParabolicAtWaist (x 0) (hx 0)) (sourceCoherentLiftAtWaist (x 0) (hx 0)))
    ∃ e : (M.realize 0 2 1 hs x hx X).model.surface.Point ≃ᵢ
        CorePoint (sourceParabolicAtWaist (x 0) (hx 0)),
      MeasurePreserving e (M.realize 0 2 1 hs x hx X).model.surface.area
        (coreArea (sourceParabolicAtWaist (x 0) (hx 0))) := by
  obtain ⟨rho,rfl⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have h := marked_native_two_cusp_core hx rho (N.core 0 2 1 hs x hx rho)
    (W0.typeData 0 3 hs).pants
  exact h

/-- The original marked source class at every point also has the SAME actual
Hecke exponent. No arbitrary spectral energy function is introduced. -/
theorem native_two_cusp_actual_exponent (D : ClassicalBorderedSlices W0)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i, 0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    ∃ rho : BorderedWP.MarkedRepresentation (W0.typeData 0 3 hs).referencePeripheral
        (carrierBoundaryLengths 2 x),
      nativeSourcePoint D 0 2 1 hs x hx rho=X ∧
      WP.V5.Spectral.HeckePoincareProof.surfaceCriticalExponent (BorderedWP.markedImage rho)=
        heckeExponent (2*Real.cosh (x 0/4)) := by
  obtain ⟨rho,hrho⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  exact ⟨rho,hrho,marked_two_cusp_exponent _ _ (W0.typeData 0 3 hs).pants x hx rho⟩

end WP.V5.Spectral.NativeActualCoreProof
