import Papers.WP.Proof.Local.GenuineCutSupport.Represented

/-! Actual native-component consumer. The represented fibre is identified
with the effective group of the SAME true cut component, by the existing
full core coordinates and the genuine sourceDeck factory identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.CutSupport
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines WP.V5.Local.CoreSL
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ActualCutFibre
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps

section Actual
variable (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance nativeLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance nativeLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
  (c:Fin (cutData B hc l kappa hi hs hd beta).components)

/-- The actual effective component group, with its nonempty actual core
proved by the true finite-cut core theorem. No arbitrary native model. -/
theorem actual_component_core_nonempty :
    (interior (CoreCover.coreDomain
      (WP.V5.CutComponentFamily.componentGroup B hc h l kappa hi hs hd beta c).val.group)).Nonempty := by
  let F:=MarkedCut.orderedCut l.group kappa
  let hS:=MarkedCut.orderedCut_simple l.group kappa hs
  let hD:=MarkedCut.orderedCut_disjoint l.group kappa hd
  let v:=(MarkedCut.componentEquiv l.group kappa hi hs hd
    (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group F v
  have hz:z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F v
  change (interior (CoreCover.coreDomain
    (cutSurface (sourceGroup B.surface h) l F z).val.group)).Nonempty
  rw [←native_core_eq B hc h l F hS hD z hz]
  exact pieceDomain_interior_nonempty l.group F z hz

def actualComponentCoreGroup : CoreGroup :=
  ⟨WP.V5.CutComponentFamily.componentGroup B hc h l kappa hi hs hd beta c,
    actual_component_core_nonempty B hc h l kappa hi hs hd beta c⟩

theorem actual_piece_sourceDeck :
    sourceDeck (pieceAt B hc l kappa hi hs hd beta c).model.surface=
      (actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val.val.group := by
  let F:=MarkedCut.orderedCut l.group kappa
  let hS:=MarkedCut.orderedCut_simple l.group kappa hs
  let hD:=MarkedCut.orderedCut_disjoint l.group kappa hd
  let z:=componentPoint B hc l kappa hi hs hd beta c
  have hz:z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  change sourceDeck (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l)
    F hS hD z hz)=(cutSurface (sourceGroup B.surface h) l F z).val.group
  exact nativeCut_sourceDeck B hc h l F hS hD z hz
end Actual

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
local instance pointLiftDiscrete (X:G.Moduli g n (fun _=>0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group:=
  source_lift_discrete (A.model g n X).surface _
local instance pointLiftFree (X:G.Moduli g n (fun _=>0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ:=
  source_lift_free (A.model g n X).surface _

/-- Every normally identified fixed-descriptor source point has exactly the
actual NN fibre of its original true native component, for every Borel test.
The identification hypothesis is consumed from the already proved family;
it is not added to any source record as a result field. -/
theorem componentFibre_eq_actual_component (hg:WP.Stable g n)
    (p:ActualPoint A hcA beta D W)
    (a:(actualDescriptor A hcA beta D W p).Isomorphism D)
    (F:PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
    (c:Fin (actualDescriptor A hcA beta D W p).components)
    (hIdent:ReindexedPieceIdentification A hcA beta D W W0 S st p a c (F (a.vertexEquiv c)))
    (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    componentFibre W0 S D st R j f hf (a.vertexEquiv c)
      ⟨actualLengths A hcA beta D W p,F⟩ =
    actualFibre R j f (actualComponentCoreGroup (A.model g n p.1) (hcA g n p.1)
      (SB.regularity g n hg p.1) (chosenSourceLift (A.model g n p.1).surface)
      (WP.V5.Stage1.TrueCutRecording.nativeTuple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
      (WP.V5.Stage1.TrueCutRecording.nativeTuple_injective (A.model g n p.1) (hcA g n p.1) _ p.2.val)
      (WP.V5.Stage1.TrueCutRecording.nativeTuple_simple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
      (WP.V5.Stage1.TrueCutRecording.nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) _ p.2.val)
      (beta p.1) c) := by
  obtain ⟨rho,C,hY,_hgenus,_hboundary,_hcusp⟩:=hIdent
  have hRep:representedBy W0 S D st
      (⟨actualLengths A hcA beta D W p,F⟩:CutModuli (W0:=W0) (D:=D) S st)
      (a.vertexEquiv c) rho:=hY
  rw [componentFibre_of_representedBy W0 S D st R j f hf (a.vertexEquiv c)
    (⟨actualLengths A hcA beta D W p,F⟩:CutModuli (W0:=W0) (D:=D) S st) rho hRep]
  have hc:=sourceDeck_eq_of_core (actualPiece A hcA beta D W p c).model.surface (markedImage rho) C
  have he:=actual_piece_sourceDeck (A.model g n p.1) (hcA g n p.1)
    (SB.regularity g n hg p.1) (chosenSourceLift (A.model g n p.1).surface)
    (WP.V5.Stage1.TrueCutRecording.nativeTuple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (WP.V5.Stage1.TrueCutRecording.nativeTuple_injective (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (WP.V5.Stage1.TrueCutRecording.nativeTuple_simple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (WP.V5.Stage1.TrueCutRecording.nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (beta p.1) c
  exact actualFibre_conjugacy R j f hf _ _ C.coordinate (hc.symm.trans he)

end WP.V5.CutSupport
