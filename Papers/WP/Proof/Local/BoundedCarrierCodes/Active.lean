import Papers.WP.Proof.Local.BoundedCarrierCodes.Carriers
import Papers.WP.Proof.Local.PreassignedCut.NativeZero
import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Coordinates

/-! A genuine nonzero native NN fibre produces an ORIGINAL physical
carrier in the finite short-boundary pool. The geometric perimeter budget
is obtained from the actual frame window, never assumed in a source field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation WP.V5.Local.WordLines WP.V5.Local.JointSupport
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.SupportCreator
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive
open WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor WP.V5.CutCoreDictionary WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) (SP:SupportingPieceClassics B hc)
local instance activeDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance activeFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l

/-- A real bounded presentation produces a member of the ORIGINAL carrier
family and shortness of its normalized complete image catalogue. Catalogue
matching is proved; no equality of independent perimeters is assumed. -/
theorem bounded_support_has_short_carrier (R:ℝ) (j:ℕ) (Y:Set B.surface.Point)
    (hBound:BoundedSupportImage B hc h l R j Y) :
    ∃Z:ShortCarrier B hc l SP (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),Z.val.val=Y := by
  obtain ⟨W,D,s,hY,hper⟩:=hBound
  let P:=originalSupportingPieces B hc l
  have hFilled:Y∈allFilledImages B hc P:=by
    refine ⟨catalog B hc h W D,?_⟩
    rw [filledImages_word_catalog]
    exact ⟨s,hY⟩
  have hFilledSP:Y∈allFilledImages B hc SP:=by
    rw [allFilledImages_creator_eq B hc SP P]
    exact hFilled
  let Z:CarrierImage B hc SP:=⟨Y,hFilledSP⟩
  let Q:=clusterSupport B hc h W D P s.val s.property
  have hshort:=normalized_catalogue_short_of_perimeter B hc l SP
    (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) Z Q.piece Q.region Q.boundary hY.symm hper
  exact ⟨⟨Z,hshort⟩,rfl⟩

variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>finiteCutQuotientSurface l.group HF F hs hd z hz
local notation "HN"=>actual_regularity (sourceGroup B.surface h) l F z HF hs hd hz
local notation "HC"=>nativeCut_source_core B hc h l F hs hd z hz
local notation "HI"=>pieceDomain_interior_nonempty l.group F z hz

/-- Nonzero of the literal actual NN fibre internally produces the fixed
source perimeter budget. The complete subgroup frame cover may have infinite
area; no finiteness of that cover is used. -/
theorem native_nn_nonzero_bounded_image (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (hn:actualFibre R j f (sourceCoreGroup S HN HC HI)≠0) :
    BoundedSupportImage B hc h l R j (sourceImage B hc l F z) := by
  by_contra hNo
  exact hn (native_actualFibre_zero B hc h l F hs hd z hz HN HC R hR j hNo f hf)

theorem native_nn_nonzero_has_short_carrier (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (hn:actualFibre R j f (sourceCoreGroup S HN HC HI)≠0) :
    ∃Y:ShortCarrier B hc l SP (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      Y.val.val=sourceImage B hc l F z :=
  bounded_support_has_short_carrier B hc h l SP R j _
    (native_nn_nonzero_bounded_image B hc h l F hs hd z hz R hR j f hf hn)

end WP.V5.BoundedCodes
