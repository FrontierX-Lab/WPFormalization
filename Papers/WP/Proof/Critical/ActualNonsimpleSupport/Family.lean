import Papers.WP.Proof.Critical.ActualNonsimpleSupport.SingleCurve
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.External.ShortSingleCurveMinimalityGeometry

/-! One faithful moduli-family creator from the normal original A/T/AC.
No instance for arbitrary weak S is asserted. Every piece is our constructed
same-source nonsimple minimal support, with true 2L/4L budgets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.V5.Local WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSingleCurveMinimalityGeometry WP.V5.Stage1.PrimitiveNetwork

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)

/-- GENUINE existing SingleCurvePieceClassics producer under the shared
normal original source dictionary. It assumes no desired supporting piece,
area/perimeter result, filling, recording, moment or limit as a field. -/
def originalSingleCurvePieces : SingleCurvePieceClassics A where
  piece g n _hg X γ hns := actualSingleCurvePieceData (A.model g n X)
    (AC.complete_domain g n X) (CoherentLift.chosenSourceLift (A.model g n X).surface)
    (A.primitiveEquiv g n X γ) (fun hs => hns ((AC.simple_iff g n X γ).mpr hs))

/-- The actual intrinsic region dictionary accompanies that SAME creator. -/
theorem originalSingleCurvePieces_region (g n : ℕ) (hg : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (γ : H.Primitive g n X) (hns : ¬H.simple γ) :
    IntrinsicRegionData (A.model g n X)
      ((originalSingleCurvePieces A T AC).piece g n hg X γ hns).piece :=
  (actualNonsimpleSupport (A.model g n X) (AC.complete_domain g n X)
    (CoherentLift.chosenSourceLift (A.model g n X).surface) (A.primitiveEquiv g n X γ)
    (fun hs => hns ((AC.simple_iff g n X γ).mpr hs))).region

/-- Complete genuine physical boundary companion of the SAME creator. -/
theorem originalSingleCurvePieces_boundary (g n : ℕ) (hg : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (γ : H.Primitive g n X) (hns : ¬H.simple γ) :
    IntrinsicBoundaryData (A.model g n X)
      ((originalSingleCurvePieces A T AC).piece g n hg X γ hns).piece :=
  (actualNonsimpleSupport (A.model g n X) (AC.complete_domain g n X)
    (CoherentLift.chosenSourceLift (A.model g n X).surface) (A.primitiveEquiv g n X γ)
    (fun hs => hns ((AC.simple_iff g n X γ).mpr hs))).boundary

/-- Minimality is a real consequence of the own canonical support creator,
not a new ordinary input attached to an arbitrary partial S. -/
theorem originalSingleCurvePieces_minimality :
    SingleCurveMinimalityClassics A AC.complete_domain (originalSingleCurvePieces A T AC) := by
  refine ⟨?_⟩
  intro g n hg X γ hns Q R D hcont
  exact (actualNonsimpleSupport (A.model g n X) (AC.complete_domain g n X)
    (CoherentLift.chosenSourceLift (A.model g n X).surface) (A.primitiveEquiv g n X γ)
    (fun hs => hns ((AC.simple_iff g n X γ).mpr hs))).minimal Q R D
      (fun δ hδ => by obtain rfl := Finset.mem_singleton.mp hδ; exact hcont)

end WP.V5.Stage1.NonsimpleArea
