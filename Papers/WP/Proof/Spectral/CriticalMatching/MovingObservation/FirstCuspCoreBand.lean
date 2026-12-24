import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.PeriodBandImage
import Papers.WP.Proof.Spectral.CriticalMatching.CoreCuspBand.DeepParameters
import Papers.WP.Proof.Geometry.Classical.ParabolicCoreTail
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ObservedCompactTrials

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingObservation
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.CoreCuspBand
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Stage1.ParabolicCoreTailClassical
open scoped UpperHalfPlane MatrixGroups

/-- Compactness is for the literal framed full-period rectangle upstairs. -/
theorem framedCompactBand_compact (P : SL(2,ℝ)) (a b : ℝ) :
    IsCompact (framedCompactBand P a b) :=
  (isCompact_Icc.prod isCompact_Icc).image
    ((Homeomorph.smul P).continuous.comp horizontalCoordinates.symm.continuous)

/-- A genuine first-generator compact full-period band lies in the INTERIOR
of the SAME actual closed axes hull. A deep open parabolic tail from the
approved ordinary theorem supplies interior containment; a parabolic
truncation is not substituted for the Nielsen core. No uniform height is
claimed here. -/
theorem first_cusp_compact_band_in_core_interior (s : Waist) :
    let w := 2*Real.cosh (s.val/4)
    ∃ e E : ℝ,0<e ∧ e<E ∧ E<1/4 ∧ 2*Real.sinh E<1 ∧
      IsCompact (framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e)) ∧
      framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e) ⊆
        interior (CoreCover.coreDomain (sourcePSLHom w).range) := by
  let w := 2*Real.cosh (s.val/4)
  have hw : 2<w := source_waist_parameter_gt_two s.val s.property
  have hp := originalA_primitive_parabolic w hw
  obtain ⟨Y,hY,htail⟩ := actual_parabolic_tail_in_core
    (sourceParabolicAtWaist s.val s.property) (literalWaistLift s)
    (sourceParabolicAtWaist_fg s.val s.property) (sourceParabolicAtWaist_noncyclic s.val s.property)
    (originalAElement w) hp.1 hp.2.1 (firstCuspFrame w) 1 (by norm_num)
    (Or.inl (firstCuspFrame_period_one w (by linarith)))
  obtain ⟨e,E,he,heE,hEq,hsmall,hdeep⟩ := exists_deep_band_parameters 1 Y (by norm_num) hY
  let P := firstCuspFrame w
  let N : Set ℍ := {z | Y<(P⁻¹ • z).im}
  have hNo : IsOpen N := isOpen_lt continuous_const
    (UpperHalfPlane.continuous_im.comp (isometry_smul ℍ P⁻¹).continuous)
  have hNsub : N ⊆ CoreCover.coreDomain (sourcePSLHom w).range := by
    intro z hz
    have hh := htail (P⁻¹ • z) hz
    change P • (P⁻¹ • z)∈CoreCover.coreDomain (sourcePSLHom w).range at hh
    simpa only [smul_inv_smul] using hh
  have hNi : N ⊆ interior (CoreCover.coreDomain (sourcePSLHom w).range) := interior_maximal hNsub hNo
  refine ⟨e,E,he,heE,hEq,hsmall,framedCompactBand_compact _ _ _,?_⟩
  apply Subset.trans _ hNi
  rintro _ ⟨⟨x,h⟩,hxh,rfl⟩
  change Y<(P⁻¹ • (P • horizontalCoordinates.symm (x,h))).im
  rw [inv_smul_smul]
  change Y<Real.exp h
  exact hdeep.trans_le (Real.exp_le_exp.mpr hxh.2.1)

universe u v wH
open MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.CriticalTrials
open WP.V5.Spectral WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.PositiveActualGroundClassical

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,wH} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- A fixed-parameter actual observed compact trial in the ORIGINAL FIRST
cusp, with its entire framed period rectangle in the same Nielsen-core
interior. The ground state and trial are supplied by existing genuine model
spectrum/positive-ground/compact-core proofs, not assumed as new fields. -/
theorem source_first_cusp_observed_compact_trial
    (D : ClassicalBorderedSlices W0) (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (ζ : ℝ) (hζ : 0<ζ) (s : Waist) :
    let := F.discrete s
    let := F.free s
    let w := 2*Real.cosh (s.val/4)
    actualFunnelEnergy F s=modelEnergy s.val ∧
    ∃ e E : ℝ,0<e ∧ e<E ∧ E<1/4 ∧ 2*Real.sinh E<1 ∧
      IsCompact (framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e)) ∧
      framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e) ⊆
        interior (CoreCover.coreDomain (sourcePSLHom w).range) ∧
      ∃ hfin : ActualPDE.surfaceArea (actualFunnelGroup s)
        (actualClosedCuspAnnulus (actualFunnelGroup s) (originalACusp w (source_waist_parameter_gt_two s.val s.property)) e E)≠⊤,
      let h := normalizedObservationL2 (actualFunnelGroup s)
        (actualClosedCuspAnnulus (actualFunnelGroup s) (originalACusp w (source_waist_parameter_gt_two s.val s.property)) e E)
        (actualClosedCuspAnnulus_closed _ _ e E).measurableSet hfin
      ‖h‖=1 ∧
      ∃ (u v : ActualPDE.Surface (actualFunnelGroup s) → ℂ)
        (hu : ActualPDE.IsSmoothSquareIntegrable (actualFunnelGroup s) u)
        (hv : MemLp v 2 (ActualPDE.surfaceArea (actualFunnelGroup s))),
        HasCompactSupport u ∧
        (∀ z,ActualPDE.positiveHyperbolicExpression (actualFunnelGroup s) u z=
          v (OrbitSurface.projection (actualFunnelGroup s) z)) ∧
        inner ℂ h (hu.2.toLp u)=1 ∧ inner ℂ (hu.2.toLp u) h=1 ∧
        ‖hv.toLp v-(actualFunnelEnergy F s:ℂ) • hu.2.toLp u‖<ζ := by
  let _ := F.discrete s
  let _ := F.free s
  let w := 2*Real.cosh (s.val/4)
  have hw : 2<w := source_waist_parameter_gt_two s.val s.property
  let _ : DiscreteTopology (twoParabolicSLGroup w) := by
    change DiscreteTopology (actualFunnelGroup s)
    exact F.discrete s
  let _ : IsCancelSMul (twoParabolicSLGroup w) ℍ := by
    change IsCancelSMul (actualFunnelGroup s) ℍ
    exact F.free s
  let c : ParabolicCuspClass (actualFunnelGroup s) := originalACusp w hw
  obtain ⟨e,E,he,heE,hEq,hsmall,hK,hcore⟩ := first_cusp_compact_band_in_core_interior s
  have hfin := actualClosedCuspAnnulus_area_finite (actualFunnelGroup s) c e E he heE hEq
  have hpos := actualClosedCuspAnnulus_area_pos (actualFunnelGroup s) c e E he heE hEq
  have hh := source_all_funnel_spectra D F hs s
  have hnc := (source_model_noncompact_and_cusp D hs s).1
  obtain ⟨g,hg,hgpos,_hgnorm,hgeig⟩ := positive_actual_bottom_eigenstate
    (actualFunnelGroup s) (F.graph s) hnc hh.2.2.1
  let h := normalizedObservationL2 (actualFunnelGroup s) (actualClosedCuspAnnulus (actualFunnelGroup s) c e E)
    (actualClosedCuspAnnulus_closed _ c e E).measurableSet hfin
  have hobs : inner ℂ h (hg.1.2.toLp g)≠0 := by
    have hp := normalizedObservationL2_inner_pos (actualFunnelGroup s) _
      (actualClosedCuspAnnulus_closed _ c e E).measurableSet hfin hpos
      g hg.1.2 (fun x => (hgpos x).2)
    intro hz
    rw [hz] at hp
    simp only [Complex.zero_re,lt_self_iff_false] at hp
  obtain ⟨u,v,hu,hv,hcu,hdesc,hobs1,hres⟩ := actual_raw_compact_trial
    (actualFunnelGroup s) (F.graph s) (actualFunnelEnergy F s) (hg.1.2.toLp g) h hgeig hobs ζ hζ
  refine ⟨hh.1,e,E,he,heE,hEq,hsmall,hK,hcore,hfin,
    normalizedObservationL2_norm _ _ _ hfin hpos,u,v,hu,hv,hcu,hdesc,hobs1,?_,hres⟩
  rw [←inner_conj_symm,hobs1]
  simp

end WP.V5.Stage1.MovingObservation
