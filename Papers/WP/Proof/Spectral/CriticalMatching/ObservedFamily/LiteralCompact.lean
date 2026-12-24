import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.CompactPhysicalObservedFamily
import Papers.WP.Proof.Spectral.Funnel.LongWaist

/-! The compact annuli and normalized observed trial family in (15.20),
with the bottom of the closed operator on the exact model funnel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelLongWaist
open WP.V5.Spectral.FunnelPingPongProof FunnelSmoothFamily MarkedPantsFamilyProposal
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CuspObservation
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups

/-- One uniform support bound precedes all actual observed trials,
and their residuals use the literal closed funnel spectral bottom. -/
theorem literal_compact_physical_observed_trials
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W) (d S : ℝ) (hd : 0 < d) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ T : ℝ, 0 < T ∧ ∀ s : Waist, s.val ∈ Icc d S →
      let w := 2 * Real.cosh (s.val / 4)
      let Γ := (sourceHom w).range
      let hw := source_waist_parameter_gt_two s.val s.property
      let _ := sourceSLGroup_discrete w hw
      let _ := sourceSLGroup_free w hw
      ∃ e E : ℝ, 0 < e ∧ e < E ∧ E < 1 / 4 ∧ 2 * Real.sinh E < 1 ∧
        let A := actualCuspBand Γ (rangeAElement w) (firstCuspFrame w) 1
          (Or.inl (rangeAElement_form w (by linarith))) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
        ∃ (f g : ActualPDE.Surface Γ → ℂ)
          (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
          (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
          (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤),
          IsCompact A ∧ HasCompactSupport f ∧
          (hf.2.toLp f, hg.toLp g) ∈ ActualOperator.closedDifferentialGraph Γ ∧
          A ⊆ OrbitSurface.projection Γ '' CoreCover.coreDomain (sourcePSLHom w).range ∧
          0 < ActualPDE.surfaceArea Γ A ∧
          ‖normalizedObservationL2 Γ A hA hfin‖ = 1 ∧
          inner ℂ (hf.2.toLp f) (normalizedObservationL2 Γ A hA hfin) = 1 ∧
          ‖hg.toLp g - (actualFunnelEnergy literalFunnelFamily s : ℂ) • hf.2.toLp f‖ < ζ ∧
          ∀ p ∈ tsupport f ∪ A,
            Metric.infDist p (OrbitSurface.projection Γ '' CoreCover.coreDomain (sourcePSLHom w).range) ≤ T ∧
            ∀ z : ℍ, OrbitSurface.projection Γ z = p →
              ∀ γ : Γ, γ ≠ 1 → ∀ (P : SL(2,ℝ)) (q : ℝ), q ≠ 0 →
                (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) →
                  Real.log ((P⁻¹ • z).im / |q|) ≤ T := by
  obtain ⟨T, hT, htrial⟩ := source_compact_physical_observed_trials D literalFunnelFamily
    (by decide) d S hd ζ hζ
  refine ⟨T, hT, ?_⟩
  intro s hs
  dsimp only
  obtain ⟨e, E, he, heE, hE, hsmall, f, g, hf, hg, hA, hfin, hcf, _, hgraph,
    hcore, harea, hnorm, _, hobs, hres, hbudget⟩ := htrial s hs
  refine ⟨e, E, he, heE, hE, hsmall, f, g, hf, hg, hA, hfin, ?_, hcf, hgraph,
    hcore, harea, hnorm, hobs, ?_, hbudget⟩
  · exact isCompact_actualCuspBand _ _ _ _ _ (by norm_num) _ _
  · rw [actual_funnel_spectral_bottom]
    exact hres

end WP.V5.Stage1.ObservedFamily
