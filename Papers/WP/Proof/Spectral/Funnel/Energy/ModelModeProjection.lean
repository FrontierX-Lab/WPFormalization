import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.NativeTwoCuspFrontier
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ModelGeometry
import Papers.WP.Proof.Spectral.Classical.PositiveActualGround

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Spectral.PositiveActualGroundClassical WP.V5.Stage1.CuspObservation
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification ConvexDomain
open scoped UpperHalfPlane MatrixGroups

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- Equation (K.13) for the normalized ground state of the literal model along
its physical cuff. Every coefficient comes from the same ground state and the
period is the cuff's geometric length. -/
theorem actual_model_ground_mode_K13 (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let k := Real.sqrt (1 / 4 - β)
    ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
      (c : Classes.Primitive Γ),
      ‖hu.1.2.toLp u‖ = 1 ∧
      hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
      Classes.length Γ c = s.val ∧
      Classes.trace Γ c = frontier (imageDomain Γ
        (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group)) ∧
      ∃ hgamma : 2 < |Matrix.trace (((deckEquiv Γ).symm (Classes.representative Γ c).deck : Γ) :
          SL(2, ℝ)).val|,
        ∀ (m : ℤ) (r : ℝ),
          let gamma := (deckEquiv Γ).symm (Classes.representative Γ c).deck
          let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s.val
          let a := fun x => Real.sqrt (s.val * Real.cosh x) • actualRadialCoefficient v m x;
          -deriv (deriv a) r +
            (k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s.val ^ 2) /
              Real.cosh r ^ 2) • a r = 0 := by
  dsimp only
  let := F.discrete s
  let := F.free s
  let Γ := actualFunnelGroup s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1 / 4 - β)
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx (i : Fin 1) : 0 < x i := s.property
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  let T := W0.typeData 0 3 hs
  obtain ⟨rho, _⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have heig := actual_funnel_ground_eigenvalue F T.reference T.referencePeripheral T.pants x hx rho
  have hnoncompact := (source_model_noncompact_and_cusp D hs s).1
  obtain ⟨u, hu, hpos, hnorm, hground⟩ :=
    positive_actual_bottom_eigenstate Γ (F.graph s) hnoncompact heig
  obtain ⟨c, hlength, htrace⟩ := native_two_cusp_full_frontier D M N hs x hx X
  let b := Classes.representative Γ c
  let gamma := (deckEquiv Γ).symm b.deck
  have hdeck : b.deck = deckEquiv Γ gamma := ((deckEquiv Γ).apply_symm_apply b.deck).symm
  have hgamma := representedAxis_hyperbolic Γ b gamma hdeck
  have hscale : translationLength (gamma : SL(2, ℝ)) = s.val :=
    (representedAxis_period_eq Γ b gamma hdeck).symm.trans hlength
  have hk : 1 / 4 - k ^ 2 = β := by
    change 1 / 4 - Real.sqrt (1 / 4 - β) ^ 2 = β
    rw [Real.sq_sqrt (sub_nonneg.mpr (actual_funnel_energy_bounds F s).2.le)]
    ring
  have hu' : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u := hk.symm ▸ hu
  refine ⟨u, hu, c, hnorm, hground, hpos, hlength, htrace, hgamma, ?_⟩
  intro m r
  have h := actual_eigenfunction_mode_K13 Γ u k hu' gamma hgamma m r
  dsimp only at h
  simpa only [hscale] using h

end WP.V5.Spectral.FunnelModes
