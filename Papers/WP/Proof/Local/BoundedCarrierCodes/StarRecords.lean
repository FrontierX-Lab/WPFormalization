import Papers.WP.Proof.Local.BoundedCarrierCodes.Records

/-! T-free actual star records and their literal native support fibres.
This indexing record has only genuine finite-cut geometry, with no bound,
integrability, WP law or statistical result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport WP.V5.Local.WordLines
open WP.V5.Local.SupportConjugation WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance starDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance starFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

/-- Only the actual physical catalogue, its simple/disjoint proofs, the
genuine component and actual all-edge incidence are stored. -/
structure StarRecord where
  catalogue:Finset B.curves.Primitive
  simple:∀c∈catalogue,SimpleTrace B c
  disjoint:∀c∈catalogue,∀d∈catalogue,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d)
  root:Fin (recordDescriptor B hc l catalogue simple disjoint beta).components
  allIncident:∀e:Fin catalogue.card,∃b:Fin 2,
    (recordDescriptor B hc l catalogue simple disjoint beta).edgeVertex (e,b)=root

def starRawCode (q:StarRecord B hc l beta) : RootedCutCode B hc l:=
  recordCode B hc l q.catalogue q.simple q.disjoint beta q.root

theorem starRawCode_injective : Function.Injective (starRawCode B hc l beta) := by
  rintro ⟨F,hF,dF,c,hcF⟩ ⟨K,hK,dK,d,hdK⟩ he
  have hFK:F=K:=congrArg Sigma.fst he
  subst K
  have hcomp:=eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hcd:c=d:=(sourceComponentIndex B hc l (nativeEdges B hc l F)
    (nativeEdges_injective B hc l F) (nativeEdges_simple B hc l F hF)
    (nativeEdges_disjoint B hc l F dF) beta).symm.injective hcomp
  subst d
  rfl

def carrierRecord (SP:SupportingPieceClassics B hc) (Y:CarrierImage B hc SP) : StarRecord B hc l beta where
  catalogue:=boundaryCatalogue B (normalizedPiece B hc l SP Y)
  simple:=boundaryCatalogue_simple B _
  disjoint:=fun a ha b hb hab=>boundaryCatalogue_disjoint B _ (normalizedBoundary B hc l SP Y) a b ha hb hab
  root:=selectedRoot B hc l beta SP Y
  allIncident:=carrier_root_star B hc l beta SP Y

theorem starRawCode_carrierRecord (SP:SupportingPieceClassics B hc) (Y:CarrierImage B hc SP) :
    starRawCode B hc l beta (carrierRecord B hc l beta SP Y)=carrierCode B hc l beta SP Y:=rfl

theorem carrierRecord_injective (SP:SupportingPieceClassics B hc) :
    Function.Injective (carrierRecord B hc l beta SP) := by
  intro Y Z he
  apply carrierCode_injective B hc l beta SP
  exact congrArg (starRawCode B hc l beta) he

variable (h:DeckRegularity B.surface)

/-- The actual full core of this SAME preassigned physical record. -/
def starGroup (q:StarRecord B hc l beta) : CoreGroup := by
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let hSN:=MarkedCut.orderedCut_simple l.group kappa hS
  let hDN:=MarkedCut.orderedCut_disjoint l.group kappa hD
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  let HF:=source_lift_finite_area B.surface hc l
  exact sourceCoreGroup (recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root)
    (actual_regularity (sourceGroup B.surface h) l FN z HF hSN hDN hz)
    (nativeCut_source_core B hc h l FN hSN hDN z hz)
    (pieceDomain_interior_nonempty l.group FN z hz)

def starFibre (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (q:StarRecord B hc l beta) : ℝ≥0∞:=
  actualFibre R j f (starGroup B hc l beta h q)

theorem nonzero_star_unique_short_carrier (SP:SupportingPieceClassics B hc)
    (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (q:StarRecord B hc l beta) (hn:starFibre B hc l beta h R j f q≠0) :
    ∃!Y:ShortCarrier B hc l SP (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      carrierRecord B hc l beta SP Y.val=q := by
  obtain ⟨Y,hY,hUnique⟩:=nonzero_record_unique_short_carrier B hc h l
    q.catalogue q.simple q.disjoint beta SP q.root q.allIncident R hR j f hf hn
  refine ⟨Y,?_,?_⟩
  · apply starRawCode_injective B hc l beta
    exact hY
  · intro Z hZ
    apply hUnique Z
    exact congrArg (starRawCode B hc l beta) hZ

end WP.V5.BoundedCodes
