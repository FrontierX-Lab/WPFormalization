import Papers.WP.Proof.Local.NonzeroCommonCut.Event
import Papers.WP.Proof.Local.CommonCutPhysicalFibres.Child
import Papers.WP.Proof.Local.ActualCutFullSupport.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.NonzeroCommonCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.JointSupport WP.V5.Local.NativeCoreEmbedding WP.V5.Local.NativeCoreDeck
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutSupport WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.CutFullSupport
open WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor WP.V5.BoundedCodes
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open FiniteCut
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (SP : SupportingPieceClassics B hc)

/-- NN activity of ANY true finite-cut child supplies a UNIQUE ORIGINAL
physical carrier with exactly the SAME child image. Extra remote cut edges
are allowed; no star condition, activity-carrier field, test regularity,
finite whole-cover mass or positivity/window hypothesis is imposed. -/
theorem nonzero_actual_child_unique_original_carrier
    (c : Fin (cutData B hc l kappa hi hs hd beta).components)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞)
    (hn : actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)≠0) :
    ∃!Y : CarrierImage B hc SP,Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model:=by
  let FN:=MarkedCut.orderedCut l.group kappa
  let hSN:=MarkedCut.orderedCut_simple l.group kappa hs
  let hDN:=MarkedCut.orderedCut_disjoint l.group kappa hd
  let z:=componentPoint B hc l kappa hi hs hd beta c
  have hz : z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  let NF:=finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) FN hSN hDN z hz
  let HNF:=actual_regularity (sourceGroup B.surface h) l FN z
    (source_lift_finite_area B.surface hc l) hSN hDN hz
  let HCF:=nativeCut_source_core B hc h l FN hSN hDN z hz
  let HIF:=pieceDomain_interior_nonempty l.group FN z hz
  let K:=sourceCoreGroup NF HNF HCF HIF
  have hDeck : sourceDeck NF=(actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val.val.group:=
    nativeCut_sourceDeck B hc h l FN hSN hDN z hz
  have hGroup : sourceGroup NF HNF=(actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val:=by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact Set.ext (fun a=>show a∈sourceDeck NF ↔
      a∈(actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val.val.group from hDeck ▸ Iff.rfl)
  have hCore : K=actualComponentCoreGroup B hc h l kappa hi hs hd beta c:=Subtype.ext hGroup
  rw [←hCore] at hn
  obtain ⟨a,ha,hFull⟩:=nonzero_nn_fibre_has_full_tuple NF HNF HCF HIF R j f hn
  obtain ⟨Y,hY,hUnique⟩:=native_full_unique_original_carrier B hc h l FN hSN hDN z hz SP a ha hFull
  have hPiece : (pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model=actualImage B l FN z:=
    originalPiece_image B hc l FN hSN hDN z hz
  refine ⟨Y,hY.trans hPiece.symm,?_⟩
  intro Z hZ
  exact hUnique Z (hZ.trans hPiece)

/-- With a Borel test the internally produced carrier also has precisely
the original ambient physical value and is genuinely active there. -/
theorem nonzero_actual_child_original_physical
    (c : Fin (cutData B hc l kappa hi hs hd beta).components)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (hn : actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)≠0) :
    ∃Y : CarrierImage B hc SP,Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
      physicalCarrierFibre B hc h SP R j f Y=
        actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c) ∧
      physicalCarrierFibre B hc h SP R j f Y≠0:=by
  obtain ⟨Y,hY,_hUnique⟩:=nonzero_actual_child_unique_original_carrier B hc h l beta kappa hi hs hd SP c R j f hn
  have he:physicalCarrierFibre B hc h SP R j f Y=
      actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c):=
    (WP.V5.Stage1.CommonCutFibres.actual_child_fibre_eq_original_physical
      B hc h l beta kappa hi hs hd SP Y c hY R j f hf).symm
  exact ⟨Y,hY,he,fun hz=>hn (he.symm.trans hz)⟩

end WP.V5.Stage1.NonzeroCommonCut
