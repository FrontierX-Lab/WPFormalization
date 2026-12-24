import Papers.WP.Proof.External.ShortIntrinsicBoundaryGeometry
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Quotient

/-! Pure geometric meanings on ordinary bound objects. No selected carrier,
core, genus, source point or old classical proof is built in these definitions. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierSourceExistence
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.ActualOrientedPrimitive

/-- Literal minimal physical carrier image: trace containment and inclusion
in every genuine competing intrinsic supporting region/completion. This is
not a chosen factory, a new assumption, or an arbitrary context equality. -/
def MinimalCarrierImage (B:BorderedGeometry.{u,v}) (gamma:B.curves.Primitive)
    (Y:Set B.surface.Point) : Prop :=
  B.curves.trace gamma⊆Y ∧
    ∀P:IntrinsicPiece B, IntrinsicRegionData B P→IntrinsicBoundaryData B P→
      B.curves.trace gamma⊆P.point '' intrinsicInterior P.model→
        Y⊆P.point '' intrinsicInterior P.model

/-- The source's literal oriented filling summand, with an actual class
identification that the terminal theorem fixes by whole raw axes and period.
No statistical or geometric result is stored in this real function. -/
def orientedCarrierTerm {h a k:ℕ} {x:Fin k→ℝ}
    (S:HuangBorderedSurface.{u,v} h a k x) (Gamma:Subgroup SL(2,ℝ))
    (classes:Classes.Primitive Gamma≃S.model.curves.Primitive)
    (f:ℝ→ℝ) (p:Primitive Gamma×ℕ) : ℝ :=
  if FullFilling S.model S.boundary (classes (forget Gamma p.1)) then
    length Gamma p.1*f (((p.2:ℝ)+1)*length Gamma p.1)/
      (2*Real.sinh ((((p.2:ℝ)+1)*length Gamma p.1)/2)) else 0

end WP.V5.Stage1.CarrierSourceExistence
