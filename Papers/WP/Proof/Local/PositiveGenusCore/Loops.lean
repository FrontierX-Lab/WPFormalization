import Papers.WP.Proof.Local.PositiveGenusCore.Model
import Papers.WP.Proof.Local.CutPairInterior.Terminal
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCoreGenus
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.Topology
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.ActualCrossing

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

/-- The genuine cusp-deleted standard realization transports these original
curves and their WHOLE crossing, and excludes ALL stock boundary components.
Physical and deleted cusp boundaries are distinguished by the actual factory. -/
theorem actual_closed_core_crossing_on_standard_model
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (a b : ClosedLoop (finiteCutQuotientSurface Delta hf F hs hd z hz).Point)
    (ha : a.Simple) (hb : b.Simple) (hcross : SingleCrossing a b)
    (hba : ∀t,a.map t∉boundary (pieceGroup Delta F z) (pieceDomain Delta F z))
    (hbb : ∀t,b.map t∉boundary (pieceGroup Delta F z) (pieceDomain Delta F z)) :
    ∃m : ℕ,∃a' b' : ClosedLoop
      (StandardOrientable.model (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus m),
      a'.Simple ∧ b'.Simple ∧ SingleCrossing a' b' ∧
      (∀t,a'.map t∉StandardOrientable.boundary (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus m) ∧
      (∀t,b'.map t∉StandardOrientable.boundary (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus m) := by
  obtain ⟨m,e,he,hboundary⟩:=actual_closed_core_open_standard_model Delta F z hz hf hs hd
  let ec := (⟨e,he.continuous⟩ : C((finiteCutQuotientSurface Delta hf F hs hd z hz).Point,
    StandardOrientable.model (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus m))
  let a':=SimpleLoopPrimitive.mapLoop ec a
  let b':=SimpleLoopPrimitive.mapLoop ec b
  have htrace (f : ClosedLoop (finiteCutQuotientSurface Delta hf F hs hd z hz).Point) :
      (SimpleLoopPrimitive.mapLoop ec f).trace=e '' f.trace:=by
    change range (e ∘ f.map)=e '' range f.map
    exact range_comp e f.map
  refine ⟨m,a',b',?_,?_,?_,?_,?_⟩
  · intro s hs t ht hst
    exact ha hs ht (he.injective hst)
  · intro s hs t ht hst
    exact hb hs ht (he.injective hst)
  · obtain ⟨p,hint,hc⟩:=hcross
    have hp:=singleCrossing_image e he a.trace b.trace p hint hc
    have haTrace : a'.trace=e '' a.trace:=htrace a
    have hbTrace : b'.trace=e '' b.trace:=htrace b
    exact ⟨e p,by simpa only [haTrace,hbTrace] using hp.1,by simpa only [haTrace,hbTrace] using hp.2⟩
  · intro t ht
    exact hba t ((hboundary (a.map t)).mpr ht)
  · intro t ht
    exact hbb t ((hboundary (b.map t)).mpr ht)

end WP.V5.Local.PositiveCoreGenus
