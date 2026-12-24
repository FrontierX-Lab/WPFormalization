import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Family
import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.ActualSingleCurve

/-! Exact original family filling record, using the SAME genuine nonsimple
support and the already proved literal whole-trace filling clause. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.NonsimpleArea
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Local WP.V5.Local.Joint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)

/-- The ORIGINAL normal family has the literal original FullFilling clause.
Every primitive/class/piece/boundary remains the creator's actual object;
no ambient pants, supplied filling, or trace-surjection field is added. -/
theorem originalSingleCurveFullFilling :
    FullSingleCurveFillingClassics A AC.complete_domain
      (originalSingleCurvePieces A T AC) := by
  constructor
  intro g n hg X γ hns
  exact PrimitiveFilling.actual_nonsimple_support_fills_clause (A.model g n X)
    (AC.complete_domain g n X) (CoherentLift.chosenSourceLift (A.model g n X).surface)
    (A.primitiveEquiv g n X γ) (fun hs => hns ((AC.simple_iff g n X γ).mpr hs))

end WP.V5.Stage1.NonsimpleArea
