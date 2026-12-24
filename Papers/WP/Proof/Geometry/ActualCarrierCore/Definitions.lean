import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Nonannular
import Papers.WP.Proof.Local.CoreCover.CoreHull

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CarrierHull
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint

/-- The actual map from the GIVEN lifted matrix group into the SAME source
PSL deck group, with original signs and effective action retained. -/
def pslHom (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) : l.group →* PSL2 :=
  (sourceDeck S).subtype.comp l.equivalence.toMonoidHom

theorem pslHom_action (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S))
    (g : l.group) (z : ℍ) : pslHom S l g • z = g • z :=
  CoherentLift.lift_action (sourceDeck S) l g z

theorem pslHom_injective (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S)) :
    Function.Injective (pslHom S l) := Subtype.val_injective.comp l.equivalence.injective

/-- The literal original upstairs PATH component of the finite geodesic
carrier. Connected-component identification is a separate proved adapter. -/
def liftedPathCarrier (B : BorderedGeometry.{u,v}) (s : Finset B.curves.Primitive) (z : ℍ) : Set ℍ :=
  pathComponentIn (B.surface.project ⁻¹' carrier B s) z

/-- ACTUAL original PSL subgroup, obtained from the TRUE based graph image.
No arbitrary group carrying a desired support is supplied. -/
def carrierPSLGroup (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s) : Subgroup PSL2 :=
  (CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz).map (pslHom B.surface l)

theorem carrierPSLGroup_le_sourceDeck (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s) :
    carrierPSLGroup B hc l s z hz ≤ sourceDeck B.surface := by
  rintro g ⟨a, _, rfl⟩
  exact (l.equivalence a).property

end WP.V5.Stage1.CarrierHull
