import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.NormalizedObservation
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ModelGeometry
import Papers.WP.Proof.Spectral.Classical.PositiveActualGround
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.ActualCompactTrials

noncomputable section
set_option autoImplicit false
universe u v w
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CuspObservation
open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.PositiveActualGroundClassical
open WP.V5.Stage1.CriticalTrials WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- Fixed-parameter genuine model observation and ONE raw compact trial.
The chosen actual parabolic band is in the complete quotient. Nielsen-core
containment, horocycle length bounds and family-uniform support are NOT
asserted by this statement. The complete model's total area may be infinite. -/
theorem source_model_annular_observed_compact_trial
    (D : ClassicalBorderedSlices W0) (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (e E : ℝ) (he : 0 < e) (heE : e < E) (hE : E < 1/4)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∀ s : Waist,
      let := F.discrete s
      let := F.free s
      actualFunnelEnergy F s=modelEnergy s.val ∧
      ∃ c : ParabolicCuspClass (actualFunnelGroup s),
        ∃ hfin : ActualPDE.surfaceArea (actualFunnelGroup s)
          (actualClosedCuspAnnulus (actualFunnelGroup s) c e E) ≠ ⊤,
        let h := normalizedObservationL2 (actualFunnelGroup s)
          (actualClosedCuspAnnulus (actualFunnelGroup s) c e E)
          (actualClosedCuspAnnulus_closed _ c e E).measurableSet hfin
        ‖h‖=1 ∧
        ∃ u v : ActualPDE.Surface (actualFunnelGroup s) → ℂ,
          ∃ hu : ActualPDE.IsSmoothSquareIntegrable (actualFunnelGroup s) u,
          ∃ hv : MemLp v 2 (ActualPDE.surfaceArea (actualFunnelGroup s)),
            HasCompactSupport u ∧
            (∀ z : ℍ,ActualPDE.positiveHyperbolicExpression (actualFunnelGroup s) u z =
              v (OrbitSurface.projection (actualFunnelGroup s) z)) ∧
            inner ℂ h (hu.2.toLp u)=1 ∧
            ‖hv.toLp v-(actualFunnelEnergy F s : ℂ) • hu.2.toLp u‖<ζ := by
  intro s
  let := F.discrete s
  let := F.free s
  have hh := source_all_funnel_spectra D F hs s
  obtain ⟨hnc,⟨c⟩⟩ := source_model_noncompact_and_cusp D hs s
  have hfin := actualClosedCuspAnnulus_area_finite (actualFunnelGroup s) c e E he heE hE
  have hpos := actualClosedCuspAnnulus_area_pos (actualFunnelGroup s) c e E he heE hE
  obtain ⟨g,hg,hgpos,_hgnorm,hgeig⟩ :=
    positive_actual_bottom_eigenstate (actualFunnelGroup s) (F.graph s) hnc hh.2.2.1
  refine ⟨hh.1,c,hfin,normalizedObservationL2_norm _ _ _ hfin hpos,?_⟩
  apply actual_raw_compact_trial (actualFunnelGroup s) (F.graph s)
    (actualFunnelEnergy F s) (hg.1.2.toLp g) _ hgeig _ ζ hζ
  have hp := normalizedObservationL2_inner_pos (actualFunnelGroup s) _
    (actualClosedCuspAnnulus_closed _ c e E).measurableSet hfin hpos
    g hg.1.2 (fun x => (hgpos x).2)
  intro hz
  rw [hz] at hp
  simp only [Complex.zero_re,lt_self_iff_false] at hp

end WP.V5.Stage1.CuspObservation
