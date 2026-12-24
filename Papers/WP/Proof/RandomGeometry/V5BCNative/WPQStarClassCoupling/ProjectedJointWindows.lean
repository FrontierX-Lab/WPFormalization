import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledLocality

/-! Exact projected-area observations of the original finite WP and
infinite q-star marks on the same successful raw coupling. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteMarkedBorel InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.MeasuredGeometry WP.V5.Spectral.ActualFilledNormal WP.V5.Stage1
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel hiding OrbitSurface

local instance projectedFiniteLiftDiscrete (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.classicalLift_discrete _ (markedGroup F q).property.2

local instance projectedFiniteLiftFree (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ :=
  CoherentLift.classicalLift_free _ (markedGroup F q).property.2

local instance projectedNativeLiftDiscrete (A : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift A d).group :=
  CoherentLift.classicalLift_discrete _ (seedNativeGroup A d).property.2

local instance projectedNativeLiftFree (A : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift A d).group ℍ :=
  CoherentLift.classicalLift_free _ (seedNativeGroup A d).property.2

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- Every successful original raw finite–infinite coupling sample has
simultaneously identical projected observations over all radii inside
the old observation with one uniform buffer. -/
theorem actual_projected_window_isometry_of_raw_success_one_margin
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (p : CodeJoined) (r : ℝ≥0) (hpos : 0 < (r : ℝ))
    (hp : ActualClassSmoothSuccess C F A r p)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (d : CompleteDecoration) (hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)) :
    let q : StrictMarkedCode := ⟨p.1.1.1,hq⟩
    let s : SupportedSeed := ⟨attachSource d p.2.2,hs⟩
    let Γ := (finiteMarkedLift F q).group
    let Δ := (seedNativeLift A s).group
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
      (T : SLOrbitSurface Γ → SLOrbitSurface Γ) (T' : SLOrbitSurface Δ → SLOrbitSurface Δ),
      Measurable T ∧ Measurable T' ∧
      IsClosed (range T) ∧ IsClosed (range T') ∧
      IsUnitCuspProjector Γ T ∧ IsUnitCuspProjector Δ T' ∧
      Measure.map T (area Γ) = (area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      Measure.map T' (area Δ) = (area Δ).restrict (range T') +
        Measure.sum (fun c => physicalHorocycleArclength Δ (P' c) 1 1 (by norm_num)) ∧
      ∀ R : ℝ≥0, (R : ℝ)+1 ≤ (r : ℝ) →
        RootedMeasuredIsometry (projectedUnitWindow Γ T (finiteMarkedOldPoint F q) R)
          (projectedUnitWindow Δ T' (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (seedPoint s.val)) R) := by
  intro q s Γ Δ
  have hOld := actual_raw_success_old_ball_eq C F A p r hp hq d hd hs
  change measuredBall (finiteMarkedClass C F q) r = measuredBall (supportedGraftClass A s) r at hOld
  rw [supportedGraftClass_eq_native C A s (A s)] at hOld
  unfold finiteMarkedClass nativeClass at hOld
  rw [measuredBall_mk,measuredBall_mk] at hOld
  obtain ⟨obs⟩ := actual_native_lifts_ball_equiv_of_quotientBallAt_eq C
    (markedGroup F q) (seedNativeGroup A s) (finiteMarkedLift F q) (seedNativeLift A s)
    (developedPoint F q) (seedPoint s.val) r hOld
  obtain ⟨P,P',T,T',hT,hT',hC,hC',hProjector,hProjector',hArea,hArea',hMatch⟩ :=
    actual_unit_projected_window_isometry_one_margin Γ Δ
  exact ⟨P,P',T,T',hT,hT',hC,hC',hProjector,hProjector',hArea,hArea',fun R h => hMatch R hpos h obs.isometry obs.root obs.area.map_eq⟩

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- Every successful original raw finite–infinite coupling sample has
simultaneously identical projected observations over all radii inside
the old observation with one uniform buffer. -/
theorem actual_projected_window_isometry_of_raw_success
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (p : CodeJoined) (r : ℝ≥0) (hpos : 0 < (r : ℝ))
    (hp : ActualClassSmoothSuccess C F A r p)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (d : CompleteDecoration) (hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)) :
    let q : StrictMarkedCode := ⟨p.1.1.1,hq⟩
    let s : SupportedSeed := ⟨attachSource d p.2.2,hs⟩
    let Γ := (finiteMarkedLift F q).group
    let Δ := (seedNativeLift A s).group
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
      (T : SLOrbitSurface Γ → SLOrbitSurface Γ) (T' : SLOrbitSurface Δ → SLOrbitSurface Δ),
      Measurable T ∧ Measurable T' ∧
      IsClosed (range T) ∧ IsClosed (range T') ∧
      IsUnitCuspProjector Γ T ∧ IsUnitCuspProjector Δ T' ∧
      Measure.map T (area Γ) = (area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      Measure.map T' (area Δ) = (area Δ).restrict (range T') +
        Measure.sum (fun c => physicalHorocycleArclength Δ (P' c) 1 1 (by norm_num)) ∧
      ∀ R : ℝ≥0, (R : ℝ)+2+unitCuspCut < (r : ℝ) →
        RootedMeasuredIsometry (projectedUnitWindow Γ T (finiteMarkedOldPoint F q) R)
          (projectedUnitWindow Δ T' (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (seedPoint s.val)) R) := by
  obtain ⟨P, P', T, T', hT, hT', hC, hC', hProjector, hProjector', hArea, hArea', hMatch⟩ :=
    actual_projected_window_isometry_of_raw_success_one_margin C F A p r hpos hp hq d hd hs
  exact ⟨P, P', T, T', hT, hT', hC, hC', hProjector, hProjector', hArea, hArea',
    fun R h => hMatch R (by linarith [unitCuspCut_pos])⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
