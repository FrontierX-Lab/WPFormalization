import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.BoundaryCatalogue
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.LiftedPantsRecognition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.NativePantsCatalogue
open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreMarking WP.V5.Local.CoreSL WP.V5.Stage1.NativePantsEnds
open WP.V5.Stage1.IntrinsicULift WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- WHOLE native pants topology, FULL physical area and boundary data now
produce both complete actual labelled systems on the SAME coherent PSL group.
No numeric original-cut cusp tag is interpreted as a peripheral catalogue. -/
theorem native_pants_has_complete_catalogues
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (hp : WP.External.PantsCluster.HasPantsTopology
      (liftBordered.{u,v} (OriginalBD.borderedGeometry Delta F z hz hf hs hd)))
    (hb : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=1)
    (hArea : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).surface.area univ=
      ENNReal.ofReal (2*Real.pi)) :
    OriginalBD.geometricGenus Delta F z hz hf hs hd=0 ∧
      Nonempty (PeripheralSystem Gamma 2) ∧ Nonempty (BoundarySystem Gamma 1) := by
  obtain ⟨hg,hc⟩ := native_zero_two_of_lifted_pants Delta F z hz hf hs hd hp hb hArea
  have hC : Nat.card (ParabolicCuspClass l.group)=2 := by rwa [hgroup] at hc
  exact ⟨hg,exists_peripheralSystem_of_two_actual_cusps Gamma l hC,
    exists_one_boundarySystem_of_cut Gamma l Delta F z hz hf hs hd hgroup hdomain hb⟩

end WP.V5.Stage1.NativePantsCatalogue
