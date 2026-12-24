import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Geometry
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Summation
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Nonnegative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.NSSecond
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.OrbitalPartition
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CarrierSourceExistence

/-- Literal original ALL-positive-repetition unbased primitive weight. -/
def primitiveWeight (B:BorderedGeometry.{u,v})(f:ℝ→ℝ)(T:ℝ)(gamma:B.curves.Primitive):ℝ:=
 ∑nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,
  B.curves.length gamma*f ((nu:ℝ)*B.curves.length gamma)/Real.sinh ((nu:ℝ)*B.curves.length gamma/2)

def nonsimpleCatalogue (B:BorderedGeometry.{u,v})(T:ℝ):Finset {gamma:B.curves.Primitive//¬SimpleTrace B gamma}:=
 (B.curves.short T).subtype (fun gamma=>¬SimpleTrace B gamma)

/-- Actual finite-cut root AH; this is not a tuple-fibre decoder. -/
def recordWeight (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)
 (q:StarRecord B hc l beta)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
 ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),primitiveWeight Q.model f T alpha

/-- The exact finite actual record region, retaining every seam germ. -/
def recordImage (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)
 (q:StarRecord B hc l beta):Set B.surface.Point:=
 let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
 Q.point '' intrinsicInterior Q.model

theorem nonsimple_eq_catalogue_sum (B:BorderedGeometry.{u,v})(f:ℝ→ℝ)(T:ℝ):
 nonsimpleOrbital B f T=∑gamma∈nonsimpleCatalogue B T,primitiveWeight B f T gamma.val:=by
 unfold nonsimpleOrbital nonsimpleCatalogue primitiveWeight
 exact (Finset.sum_subtype_eq_sum_filter _).symm

/-- Original unbased AH product, ALL nu, ordered classes and diagonal. -/
theorem nonsimple_product_eq_primitive_pairs (B:BorderedGeometry.{u,v})
 (f g:ℝ→ℝ)(T:ℝ):
 nonsimpleOrbital B f T*nonsimpleOrbital B g T=
 ∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
  primitiveWeight B f T gamma.val*primitiveWeight B g T delta.val:=by
 rw [nonsimple_eq_catalogue_sum,nonsimple_eq_catalogue_sum,Finset.sum_mul_sum]

theorem primitiveWeight_nonnegative (B:BorderedGeometry.{u,v})
 (f:ℝ→ℝ)(T:ℝ)(hf:∀t,0≤f t)(gamma:B.curves.Primitive):
 0≤primitiveWeight B f T gamma:=by
 apply Finset.sum_nonneg
 intro nu _
 have hl:0≤B.curves.length gamma:=(B.curves.representative gamma).period_pos.le
 exact div_nonneg (mul_nonneg hl (hf _)) (Real.sinh_nonneg_iff.mpr (by positivity))

theorem recordWeight_nonnegative (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)
 (q:StarRecord B hc l beta)(f:ℝ→ℝ)(T:ℝ)(hf:∀t,0≤f t):
 0≤recordWeight B hc l beta q f T:=by
 apply Finset.sum_nonneg
 intro alpha _
 exact primitiveWeight_nonnegative _ f T hf alpha

variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u0,v0} Psi}
 {H:HyperbolicCurveGeometry.{u0,v0,w0} G}{A:AmbientRealization H}
 {hcA:CompleteAmbient A}{SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)
 (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}
 (beta:Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)

include W0 h in
theorem recordWeight_eq_ambient_minimum (q:StarRecord B hc l beta)(f:ℝ→ℝ)(T:ℝ):
 recordWeight B hc l beta q f T=
 ∑gamma∈(B.curves.short T).filter (fun gamma=>¬SimpleTrace B gamma ∧
  MinimalCarrierImage B gamma (recordImage B hc l beta q)),primitiveWeight B f T gamma:=by
 exact WP.V5.CutFillingPrimitive.record_orbital_eq_ambient_minimum W0 B hc h l beta q f T

end WP.V5.NSSecond
