import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.Objects
import Papers.WP.Proof.Spectral.ModelSpectrum.SourceFunnelSpectrumFamily
import Papers.WP.Proof.Spectral.Hecke.Group.OriginalFunnelIdentification

/-! The two factors in the funnel-model zeta regularization are on one actual model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.ModelZeta

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped ENNReal

/-- The actual whole waist contributes both orientations to the original
Euler product. The spectral product includes every real eigenvalue below
the quarter threshold with its actual closed-operator multiplicity. -/
theorem original_actual_funnel_regularization_factors
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let _ := F.discrete s
    let _ := F.free s
    let L := ActualOperator.laplacian Γ (F.graph s)
    let w := 2*Real.cosh (s.val/4)
    let AB := parabolicA w*parabolicB w
    let Λ := sourceParabolicAtWaist s.val s.property
    ∃ c : Classes.Primitive Γ,
      Classes.trace Γ c = OrbitSurface.projection Γ '' WP.V5.Local.BasedCarrier.axisSet
        (QuotientGroup.mk AB : WP.V5.Local.PSL2) ∧
      Classes.trace Γ c = frontier (imageDomain Γ (CoreCover.coreDomain Λ.val.group)) ∧
      ∀ z : ℂ,
        (∏' j : ℕ,
          (1-Complex.exp (-((z+(j:ℂ))*(Classes.length Γ c : ℂ))))^2) = waistFactor s.val z ∧
        (∏' lam : {lam : ℝ // lam < 1/4 ∧ PartialSpectral.IsEigenvalue L lam},
          ((lam.val:ℂ)-z*(1-z))^Nat.floor (PartialSpectral.multiplicity L lam.val).toReal) = spectralFactor s.val z := by
  dsimp only
  let Γ := actualFunnelGroup s
  let _ := F.discrete s
  let _ := F.free s
  let L := ActualOperator.laplacian Γ (F.graph s)
  let β := actualFunnelEnergy F s
  obtain ⟨c,hLen,hTrace,hWhole,_⟩ := original_AB_waist_is_full_frontier D M N F hs s
  obtain ⟨hBeta,hBounds,hEigen,hMult,hOnly,_⟩ := source_all_funnel_spectra D F hs s
  let U := {lam : ℝ // lam < 1/4 ∧ PartialSpectral.IsEigenvalue L lam}
  let β₀ : U := ⟨β,hBounds.2,hEigen⟩
  refine ⟨c,hTrace,hWhole,fun z => ⟨?_,?_⟩⟩
  · simp only [hLen,waistFactor,waistBaseFactor]
  · let f (lam : U) := ((lam.val:ℂ)-z*(1-z))^Nat.floor (PartialSpectral.multiplicity L lam.val).toReal
    have hSingle (lam : U) (hne : lam ≠ β₀) : f lam = 1 :=
      (hne (Subtype.ext ((hOnly lam.val lam.property.1.le).mp lam.property.2))).elim
    change (∏' lam : U, f lam) = _
    rw [(hasProd_single β₀ hSingle).tprod_eq]
    change ((β:ℂ)-z*(1-z))^Nat.floor (PartialSpectral.multiplicity L β).toReal = _
    have hMultiplicity : PartialSpectral.multiplicity L β = 1 := hMult
    rw [hMultiplicity]
    norm_num [hBeta,spectralFactor,β]

end WP.V5.Spectral.ModelZeta
