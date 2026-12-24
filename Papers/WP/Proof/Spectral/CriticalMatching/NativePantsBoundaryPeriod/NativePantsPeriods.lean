import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OneBoundaryPeriod
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.NativePantsCatalogues

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreMarking WP.V5.Stage1.NativePantsEnds WP.V5.Stage1.NativePantsCatalogue
open WP.V5.Stage1.IntrinsicULift WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Complete actual peripheral/boundary catalogues with the original native
physical slot and its full period retained, on the SAME real cut/core/group. -/
theorem native_pants_has_period_preserving_catalogues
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
      ∃ _Q : PeripheralSystem Gamma 2, ∃ bd : BoundarySystem Gamma 1,
        ∀ j,bd.lengths (Fin.cast hb j)=
          (OriginalBD.borderedGeometry Delta F z hz hf hs hd).curves.length
            ((boundaryRealization Delta F z hz hf hs hd).curve j) := by
  obtain ⟨hg,hc⟩ := native_zero_two_of_lifted_pants Delta F z hz hf hs hd hp hb hArea
  have hC : Nat.card (ParabolicCuspClass l.group)=2 := by rwa [hgroup] at hc
  obtain ⟨Q⟩ := exists_peripheralSystem_of_two_actual_cusps Gamma l hC
  obtain ⟨bd,hbd⟩ := exists_one_boundarySystem_with_native_periods Gamma l Delta F z hz hf hs hd
    hgroup hdomain hb
  exact ⟨hg,Q,bd,hbd⟩

end WP.V5.Stage1.NativePantsBoundaryPeriod
