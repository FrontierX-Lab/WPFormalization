import Papers.WP.Proof.Local.ActualCutComponentFamily.Components

/-! Honest finite dependent choice: all true components and markings are
selected before every observable. NO joint measurable selection is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutComponentFamily
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {B0:SourceBundle A hcA}
  (W0:ClassicalWPSource B0) (Slices:ClassicalBorderedSlices W0)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance jointLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance jointLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (κ:Fin k→Classes.Primitive l.group) (hi:Function.Injective κ)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (beta:Fin n≃ParabolicCuspClass l.group)

/-- ONE finite family of actual holonomies, full native/original coordinates
and SAME-G points. Actual genus, EVERY original cusp and both sides of every
edge are retained through the complete actual marking records. They are
selected before ALL R/j/f/Psi; this states no Borel regularity in input X/cut. -/
theorem exists_all_component_source_family :
    let D:=cutData B hc l κ hi hs hd beta
    let Q:=fun c=>pieceAt B hc l κ hi hs hd beta c
    let st:=fun c=>cut_stable B hc l κ hi hs hd beta c
    let Src:=fun c=>W0.typeData (D.genus c) (D.boundaryCount c) (st c)
    let L:=fun c=>D.boundaryLengths (sourceEdgeLengths B hc l κ) c
    ∃(M:∀c,CoreMarking (Src c).reference (componentGroup B hc h l κ hi hs hd beta c)
        (WP.V5.Local.CuspLabels.reindexPeripheral (Src c).referencePeripheral
          (sourceSlotEquiv B hc l κ hi hs hd beta c))
        (componentCusps B hc h l κ hi hs hd beta c) (componentBoundaries B hc h l κ hi hs hd beta c))
      (rho:∀c,MarkedRepresentation (Src c).referencePeripheral (L c))
      (_C0:∀c,CoreCoordinateRealization (componentNativeSurface B hc l κ hi hs hd beta c) (markedImage (rho c)))
      (_C:∀c,CoreCoordinateRealization (Q c).model.surface (markedImage (rho c)))
      (Y:∀c,G.Moduli (D.genus c) (D.boundaryCount c) (L c)),
      ∀c,(rho c).val=(M c).representation ∧
        markedImage (rho c)=componentGroup B hc h l κ hi hs hd beta c ∧
        (Slices.typeSource (D.genus c) (D.boundaryCount c) (st c)).toOriginal (L c)
          (sourceBoundaryVector_nonnegative B hc l κ hi hs hd beta c) (toModuli (rho c))=Y c := by
  dsimp only
  choose M rho C0 C Y hr hi hY using exists_component_source_point W0 Slices B hc h l κ hi hs hd beta
  exact ⟨M,rho,C0,C,Y,fun c=>⟨hr c,hi c,hY c⟩⟩
end WP.V5.CutComponentFamily
