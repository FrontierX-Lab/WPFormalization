import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.CanonicalSingletonGraph
import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.FiniteCutSingletonFilling
import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.SameMarkedFilling
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibreCoreTransport
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreBorel
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.StrongClassical

/-! The genuine whole-core hull equivalence transfers from the actual even
double's finite cut to any physical model of that same oriented marked core. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
universe u v w x y

namespace WP.V5.AllFaceOrbital

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier
open WP.V5.Local.SupportConjugation WP.V5.Local.WordLines WP.V5.Local.WordMinimum
open WP.V5.Local.BoundaryWords WP.V5.Stage1 WP.V5.NSSecond
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.CompleteFiniteType

set_option maxHeartbeats 550000 in
-- The actual finite seam and both induced core coordinate records are kept definitionally aligned.
theorem marked_fullFilling_iff_componentCoreFull
    {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
    {Γ : SurfaceGroup} {B : BorderedGeometry.{x, y}}
    (C : CoreCoordinateRealization B.surface Γ) (R : BoundaryRealization B)
    (hFG : (Deck Γ).FG) (hNC : ¬IsCyclic (Deck Γ)) (a : PSLAxis Γ) :
    FullFilling B R (B.curves.classOf (C.markedAxisEquiv a)) ↔
      componentCoreFull Γ (exactAxisWords (fun _ : Fin 1 => (a.deck : PSL2))) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let l := CoherentLift.surfaceLift Γ
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  let K := CoreCover.coreDomain (Deck Γ)
  let hi := FGCore.core_invariant (Deck Γ) l
  let hK := CoreCover.coreDomain_closed (Deck Γ)
  let hv := CoreCover.coreDomain_convex (Deck Γ)
  obtain ⟨⟨o,ho⟩,hgeo,hf,hFrontier⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hFG hNC
  have hB := CompactCoreBoundary.boundary_compact_of_projected_frontier l.group K hi hK hFrontier
  let Δ := wallEvenSL l.group K o ho
  let : DiscreteTopology Δ := wallEvenSL_discrete l.group K hi hK hv hgeo o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free l.group K hi hK hv hgeo o ho
  let F := CoreDoubleSeam.seamClasses l.group K hi hK hv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen l.group K hi hK hv hgeo o ho hB ho
  let hE := CoreCatalogue.even_finite_area l.group K hi hK hv hgeo o ho hf
  let hS := CoreDoubleSeam.seamClasses_simple l.group K hi hK hv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint l.group K hi hK hv hgeo o ho hB
  let M := CoreDoubleSeam.borderedGeometry l.group K hi hK hv hgeo o ho hB hf
  let R₀ := CoreDoubleSeam.boundaryRealization l.group K hi hK hv hgeo o ho hB hf
  have hEq := CoreDoubleSeam.borderedGeometry_surface l.group K hi hK hv hgeo o ho hB hf
  let M₀ : CoreCoordinateRealization M.surface Γ := by
    rw [show M.surface = _ from hEq]
    exact canonicalCoreCoordinates Γ l C.geometry ⟨o,ho⟩ hgeo hf
  let α := M.curves.classOf (M₀.markedAxisEquiv a)
  have hMark := sameMarkedCore_fullFilling_iff C M₀ R R₀
    (B.curves.classOf (C.markedAxisEquiv a))
  have hClass : sameMarkedCorePrimitiveEquiv C M₀
      (B.curves.classOf (C.markedAxisEquiv a)) = α := by
    let b := C.markedAxisEquiv.symm (B.curves.representative
      (B.curves.classOf (C.markedAxisEquiv a)))
    have hClass : B.curves.classOf (C.markedAxisEquiv b) =
        B.curves.classOf (C.markedAxisEquiv a) := by
      change B.curves.classOf (C.markedAxisEquiv (C.markedAxisEquiv.symm
        (B.curves.representative (B.curves.classOf (C.markedAxisEquiv a))))) = _
      rw [C.markedAxisEquiv.apply_symm_apply,B.curves.class_representative]
    exact (M₀.marked_axis_class_eq_iff M.curves _ _).mpr
      ((C.marked_axis_class_eq_iff B.curves _ _).mp hClass)
  rw [hClass] at hMark
  let Z := completeBorderedGeometry Δ hE
  let m := WP.V5.Spectral.ActualTraceReview.completeSourceLift Δ hE
  let hZ : DeckRegularity Z.surface :=
    ⟨CollarLifted.actual_sourceDeck_discrete Z.surface,
      CollarLifted.actual_sourceDeck_torsionFree Z.surface⟩
  have hHull : FullFilling M R₀ α ↔ graphHullFillsDomain M.surface (M.curves.trace α) :=
    finiteCut_fullFilling_iff_graphHull W0 Z rfl hZ m F hS hD o hO α
  exact hMark.trans (hHull.trans (marked_singleton_graphHull_iff_componentCoreFull M M₀ a))

end WP.V5.AllFaceOrbital
