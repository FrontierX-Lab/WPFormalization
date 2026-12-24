import Papers.WP.Proof.Local.BasedCarrier.SupportingClosure
import Papers.WP.Proof.Local.CutTree.EllipticAxes

/-! A literal source/PSL point and trace dictionary, using the already fixed
covering projection. No extra native metric or isometry choice is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.SupportCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CutTree
open WP.External.HyperbolicPacking

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (h : DeckRegularity S)

def sourceRead : S.Point ≃ OrbitSurface (sourceGroup S h) :=
  (quotientSourceEquiv S hc h).symm

@[simp] theorem sourceRead_project (z : ℍ) :
    sourceRead S hc h (S.project z) = projection (sourceGroup S h) z :=
  sourceEquiv_projection S hc h z

theorem sourceRead_trace (C : PrimitiveGeometry.{u,v} S) (c : C.Primitive) :
    sourceRead S hc h '' C.trace c =
      pslAxisTrace (sourceGroup S h) (sourceCurveAxis S C h c) := by
  rw [PrimitiveGeometry.trace, Set.image_image]
  have he : (fun z => sourceRead S hc h (S.project z)) = projection (sourceGroup S h) := by
    funext z
    exact sourceRead_project S hc h z
  rw [he]
  rfl

theorem sourceRead_wordTrace (w : PSL2) :
    sourceRead S hc h '' closedWordTrace S w =
      projection (sourceGroup S h) '' axisSet w := by
  rw [closedWordTrace, Set.image_image]
  have he : (fun z => sourceRead S hc h (S.project z)) = projection (sourceGroup S h) := by
    funext z
    exact sourceRead_project S hc h z
  rw [he]

end WP.V5.Local.SupportCut
