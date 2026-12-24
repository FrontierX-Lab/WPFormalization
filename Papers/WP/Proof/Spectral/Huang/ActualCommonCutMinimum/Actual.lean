import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Minimum
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pieces

/-! Actual ordered-cut specialization and same-image orbital covariance.
Both sides are genuine factory pieces; equality of orbital sums follows
from their OWN finite ambient primitive/minimum dictionary. No metric map
or isometry is inferred merely from their images. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.CarrierSourceExistence WP.V5.NSSecond WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.OriginalBD FiniteCut.IntrinsicBoundary
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance actualMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance actualMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n k:ℕ} (beta:Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)
  (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- ALL actual components of ANY ordered simple/disjoint cut have the
original ambient-minimum finite-sum formula, without allIncident. -/
theorem pieceAt_orbital_eq_ambient_minimum
    (c:Fin (cutData B hc l kappa hi hs hd beta).components) (f:ℝ→ℝ) (T:ℝ):
    let Q:=pieceAt B hc l kappa hi hs hd beta c
    (∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
      primitiveWeight Q.model f T alpha)=
    ∑gamma∈(B.curves.short T).filter (fun gamma=>¬SimpleTrace B gamma ∧
      MinimalCarrierImage B gamma (Q.point '' intrinsicInterior Q.model)),
      primitiveWeight B f T gamma:=by
  let F:=MarkedCut.orderedCut l.group kappa
  let hsF:=MarkedCut.orderedCut_simple l.group kappa hs
  let hdF:=MarkedCut.orderedCut_disjoint l.group kappa hd
  let z:=componentPoint B hc l kappa hi hs hd beta c
  have hz:z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  exact sourcePiece_orbital_eq_ambient_minimum B hc l F hsF hdF z hz W0 h f T

/-- Genuine same-original-image AH covariance for ANY two actual cut
components. The result is derived from explicit finite primitive bijections,
not from an unproved same-image isometry or a paper orbital equation field. -/
theorem pieceAt_orbital_eq_of_image {m:ℕ}
    (tau:Fin m→Classes.Primitive l.group) (ti:Function.Injective tau)
    (ts:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (tau i)).axis)
      (Ico 0 (Classes.length l.group (tau i))))
    (td:∀i j,i≠j→Disjoint (Classes.trace l.group (tau i)) (Classes.trace l.group (tau j)))
    (c:Fin (cutData B hc l kappa hi hs hd beta).components)
    (d:Fin (cutData B hc l tau ti ts td beta).components)
    (hImage:(pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model=
      (pieceAt B hc l tau ti ts td beta d).point ''
        intrinsicInterior (pieceAt B hc l tau ti ts td beta d).model)
    (f:ℝ→ℝ) (T:ℝ):
    (∑alpha∈((pieceAt B hc l kappa hi hs hd beta c).model.curves.short T).filter
      (FullFilling (pieceAt B hc l kappa hi hs hd beta c).model
        (pieceAt B hc l kappa hi hs hd beta c).boundary),
      primitiveWeight (pieceAt B hc l kappa hi hs hd beta c).model f T alpha)=
    ∑alpha∈((pieceAt B hc l tau ti ts td beta d).model.curves.short T).filter
      (FullFilling (pieceAt B hc l tau ti ts td beta d).model
        (pieceAt B hc l tau ti ts td beta d).boundary),
      primitiveWeight (pieceAt B hc l tau ti ts td beta d).model f T alpha:=by
  rw [pieceAt_orbital_eq_ambient_minimum B hc l beta kappa hi hs hd W0 h c f T,
    pieceAt_orbital_eq_ambient_minimum B hc l beta tau ti ts td W0 h d f T,hImage]

end WP.V5.AHCommonMinimum
