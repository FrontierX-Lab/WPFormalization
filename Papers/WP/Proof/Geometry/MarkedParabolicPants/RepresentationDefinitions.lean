import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Papers.WP.Proof.Local.CoreCover.CoreHull
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.MarkedPantsFamilyProposal
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis WP.V5.Local
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- Literal free-group representation of a supplied ordered matrix pair. -/
def pairRepresentation (X Y : SL(2,ℝ)) : FreeGroup Bool →* SL(2,ℝ) :=
  FreeGroup.lift (fun b => if b then X else Y)

/-- The actual effective projective image, for the unchanged axes hull. -/
def pairEffectiveGroup (X Y : SL(2,ℝ)) : Subgroup PSL2 :=
  (pairRepresentation X Y).range.map
    (QuotientGroup.mk' (Subgroup.center SL(2,ℝ)))

/-- Euclidean expression of an actual H² map, zero only outside the open
upper half-plane. All smoothness below is ON that genuine open domain. -/
def planeExpression (f : ℍ → ℍ) (z : ℂ) : ℂ :=
  if h : 0 < z.im then (f ⟨z,h⟩ : ℂ) else 0


end WP.V5.Stage1.MarkedPantsFamilyProposal
