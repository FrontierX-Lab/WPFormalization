import Papers.WP.Proof.Local.CarrierRootedCut.Image

/-! An ORIGINAL normalized physical carrier has an injective T-free actual
rooted-cut code. The inverse image is its literal open cut component. This
is not surjectivity for arbitrary cuts or a global gluing/disintegration law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CarrierRootedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.CarrierCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance codeLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance codeLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

/-- Actual finite cutting classes and actual original complement component. -/
abbrev RootedCutCode := ΣF:Finset B.curves.Primitive,
  ConnectedComponents (sourceComplement B hc l (nativeEdges B hc l F))

def codeImage (q:RootedCutCode B hc l) : Set B.surface.Point :=
  {p | ∃hp:p∈sourceComplement B hc l (nativeEdges B hc l q.1),ConnectedComponents.mk ⟨p,hp⟩=q.2}

theorem codeImage_component (F:Finset B.curves.Primitive)
    (hs:∀c∈F,SimpleTrace B c)
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))
    {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
    (c:Fin (cutData B hc l (nativeEdges B hc l F) (nativeEdges_injective B hc l F)
      (nativeEdges_simple B hc l F hs) (nativeEdges_disjoint B hc l F hd) beta).components) :
    codeImage B hc l ⟨F,(sourceComponentIndex B hc l (nativeEdges B hc l F) (nativeEdges_injective B hc l F)
      (nativeEdges_simple B hc l F hs) (nativeEdges_disjoint B hc l F hd) beta).symm c⟩=
      (pieceAt B hc l (nativeEdges B hc l F) (nativeEdges_injective B hc l F)
        (nativeEdges_simple B hc l F hs) (nativeEdges_disjoint B hc l F hd) beta c).point ''
      intrinsicInterior (pieceAt B hc l (nativeEdges B hc l F) (nativeEdges_injective B hc l F)
        (nativeEdges_simple B hc l F hs) (nativeEdges_disjoint B hc l F hd) beta c).model := by
  rw [pieceAt_image]
  ext p
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨hp,?_⟩
    exact (congrArg (sourceComponentIndex B hc l _ _ _ _ beta) hq).trans
      ((sourceComponentIndex B hc l _ _ _ _ beta).apply_symm_apply c)
  · rintro ⟨hp,hq⟩
    refine ⟨hp,?_⟩
    apply (sourceComponentIndex B hc l _ _ _ _ beta).injective
    exact hq.trans ((sourceComponentIndex B hc l _ _ _ _ beta).apply_symm_apply c).symm

variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (SP:SupportingPieceClassics B hc)

def selectedRoot (Y:CarrierImage B hc SP) :
    Fin (boundaryDescriptor B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)).components :=
  Classical.choose (exists_unique_boundary_root B hc l beta (normalizedPiece B hc l SP Y)
    (normalizedRegion B hc l SP Y) (normalizedBoundary B hc l SP Y) (normalized_nonempty B hc l SP Y))

theorem selectedRoot_image (Y:CarrierImage B hc SP) :
    (normalizedPiece B hc l SP Y).point '' intrinsicInterior (normalizedPiece B hc l SP Y).model=
      (boundaryPiece B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)
        (selectedRoot B hc l beta SP Y)).point ''
      intrinsicInterior (boundaryPiece B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)
        (selectedRoot B hc l beta SP Y)).model :=
  (Classical.choose_spec (exists_unique_boundary_root B hc l beta (normalizedPiece B hc l SP Y)
    (normalizedRegion B hc l SP Y) (normalizedBoundary B hc l SP Y) (normalized_nonempty B hc l SP Y))).1

def carrierCode (Y:CarrierImage B hc SP) : RootedCutCode B hc l :=
  ⟨boundaryCatalogue B (normalizedPiece B hc l SP Y),
    (sourceComponentIndex B hc l _ _ _ _ beta).symm (selectedRoot B hc l beta SP Y)⟩

/-- Genuine inverse on every original physical carrier, at the level of
actual open subsets; this proves injectivity independently of all choices. -/
theorem codeImage_carrierCode (Y:CarrierImage B hc SP) :
    codeImage B hc l (carrierCode B hc l beta SP Y)=Y.val := by
  calc
    _ = (boundaryPiece B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)
          (selectedRoot B hc l beta SP Y)).point ''
        intrinsicInterior (boundaryPiece B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)
          (selectedRoot B hc l beta SP Y)).model :=
      codeImage_component B hc l _ (boundaryCatalogue_simple B _)
        (fun a ha b hb hab=>boundaryCatalogue_disjoint B _ (normalizedBoundary B hc l SP Y) a b ha hb hab) beta _
    _ = _ := (selectedRoot_image B hc l beta SP Y).symm
    _ = Y.val := normalized_image B hc l SP Y

theorem carrierCode_injective : Function.Injective (carrierCode B hc l beta SP) := by
  intro Y Z he
  apply Subtype.ext
  have hI:=congrArg (codeImage B hc l) he
  simpa only [codeImage_carrierCode] using hI

/-- Same catalogue AND same nonempty actual component image recover the
same raw rooted code. Extra outside--outside cut edges are not ignored. -/
theorem code_eq_of_image_eq (a b:RootedCutCode B hc l) (hF:a.1=b.1)
    (hI:codeImage B hc l a=codeImage B hc l b) (hne:(codeImage B hc l a).Nonempty) : a=b := by
  obtain ⟨F,q⟩:=a
  obtain ⟨K,r⟩:=b
  cases hF
  obtain ⟨p,⟨hp,hpq⟩⟩:=hne
  obtain ⟨_hp,hpr⟩:=hI ▸ (show p∈codeImage B hc l ⟨F,q⟩ from ⟨hp,hpq⟩)
  exact congrArg (Sigma.mk F) (hpq.symm.trans hpr)

/-- The normalized actual code is independent of the qualitative support
creator and of all carrier presentation choices, for the SAME physical Y. -/
theorem carrierCode_creator_independent (SP2:SupportingPieceClassics B hc)
    (Y:CarrierImage B hc SP) (Z:CarrierImage B hc SP2) (hY:Y.val=Z.val) :
    carrierCode B hc l beta SP Y=carrierCode B hc l beta SP2 Z := by
  apply code_eq_of_image_eq B hc l
  · exact boundaryCatalogue_image_eq B hc l _ _ (normalizedRegion B hc l SP Y)
      (normalizedRegion B hc l SP2 Z) (normalizedBoundary B hc l SP Y) (normalizedBoundary B hc l SP2 Z)
      ((normalized_image B hc l SP Y).trans (hY.trans (normalized_image B hc l SP2 Z).symm))
  · rw [codeImage_carrierCode,codeImage_carrierCode]
    exact hY
  · rw [codeImage_carrierCode,←normalized_image B hc l SP Y]
    exact normalized_nonempty B hc l SP Y

/-- Original cusp markings are preserved elsewhere; changing their catalogue
labels does not change this underlying physical boundary/component code. -/
theorem carrierCode_cusp_catalogue_independent {n2:ℕ} (beta2:Fin n2≃ParabolicCuspClass l.group)
    (Y:CarrierImage B hc SP) : carrierCode B hc l beta SP Y=carrierCode B hc l beta2 SP Y := by
  apply code_eq_of_image_eq B hc l
  · rfl
  · rw [codeImage_carrierCode,codeImage_carrierCode]
  · rw [codeImage_carrierCode,←normalized_image B hc l SP Y]
    exact normalized_nonempty B hc l SP Y
end WP.V5.CarrierRootedCut
