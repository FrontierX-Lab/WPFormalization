import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.NativePantsPeriods
import Papers.WP.Proof.Local.FiniteCutCoreDictionary.NativeCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v uHP vHP
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreMarking WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary
open scoped UpperHalfPlane MatrixGroups ENNReal
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance actualNativeLiftDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance actualNativeLiftFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z∈cutOpen l.group F)

/-- The actual computed cut subgroup and inherited coherent lift, together
with the genuine EVERY-cut Nielsen-core dictionary, discharge group/domain
compatibility internally. WHOLE topology/area/physical-slot conclusions of
original leaf completion supply the remaining native recognition input. -/
theorem actual_native_pants_catalogues
    (hp : WP.External.PantsCluster.HasPantsTopology (liftBordered.{uHP,vHP} (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)))
    (hb : ((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).boundaries=1) (hArea : ((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).surface.area univ=ENNReal.ofReal (2*Real.pi)) :
    OriginalBD.geometricGenus l.group F z hz (source_lift_finite_area B.surface hc l) hs hd=0 ∧
      ∃ _Q : PeripheralSystem (cutSurface (sourceGroup B.surface h) l F z) 2, ∃ bd : BoundarySystem (cutSurface (sourceGroup B.surface h) l F z) 1,
        ∀ j,bd.lengths (Fin.cast hb j)=((OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)).curves.length
          ((boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curve j) := by
  let lH := cutLift (sourceGroup B.surface h) l F z
  have hgroup : pieceGroup l.group F z=lH.group := (cutLift_group (sourceGroup B.surface h) l F z).symm
  let _ : DiscreteTopology lH.group := hgroup ▸ (inferInstance : DiscreteTopology (pieceGroup l.group F z))
  let _ : IsCancelSMul lH.group ℍ := hgroup ▸ (inferInstance : IsCancelSMul (pieceGroup l.group F z) ℍ)
  exact native_pants_has_period_preserving_catalogues (cutSurface (sourceGroup B.surface h) l F z) lH l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
    hgroup (native_core_eq B hc h l F hs hd z hz) hp hb hArea

end WP.V5.Stage1.NativePantsBoundaryPeriod
