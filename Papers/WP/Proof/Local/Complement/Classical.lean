import Papers.WP.Proof.Local.CutTree.ComponentConvexity
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Local.CoreEnds.Exclusion
import Papers.WP.Proof.Local.CoreCover.SourceContinuity

/-! Ordinary geometry of actual lifts of a simple geodesic cut. No filled
support, short words, common vertex choice, or statistical data occur. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.Complement.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover
open WP.External.ShortSupportingPieceGeometry

/-- The closure of an actual upstairs cut component is convex, with no
extra interior points. This is ordinary complete geodesic-cut universal
cover geometry (Martelli, Definition 1.12/Theorem 1.13/Corollary 1.14,
printed p.52, together with the Scott–Wall covering-component dictionary).
It also follows directly from the same-sign Klein halfspaces of all actual
lifted walls; the existing project's SL version proves that argument. -/
theorem cut_component_geometry (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (_hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) :
    geodesicallyConvex (componentClosure Gamma cut c) ∧
      interior (componentClosure Gamma cut c) = componentRegion Gamma cut c := by
  exact ⟨WP.Geometry.HyperbolicModel.FiniteCut.geodesicallyConvex_of_klein_convex _
      (closure_component_klein_convex Gamma cut c),
    interior_closure_componentRegion Gamma cut c⟩

end WP.V5.Local.Complement.Classical
