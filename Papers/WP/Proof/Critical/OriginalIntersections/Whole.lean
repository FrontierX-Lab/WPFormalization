import Papers.WP.Proof.Critical.OriginalIntersections.Skeleton
import Papers.WP.Proof.External.BorderedGeodesicClassics

/-! Original-context Stage1 producers. The generic ordinary geometry leaf is
applied internally; no desired recording/count/limit field or extra public
supplier premise is present. Original public declarations are unchanged. -/
noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Stage1.OriginalIntersections
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical Filter
open scoped _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
include A AC Cuts

/-- Full original I.3 intersecting-tuple measurable-majorant clause, on the
original normal A/T/AC/Cuts/MI context and with its complete quantifiers. -/
theorem original_intersecting_majorant
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (L : ℝ) (hL : 0≤L)
    (c : ℝ) (hc : 0<c) :
    UniformSequenceMeasurableHalfPowerMajorant
      (fun _ _ X=>allShortIntersectingSimpleTupleCount T X r L) c :=
  uniform_measurable_half_majorant A T AC Cuts
    WP.Geometry.Classical.bordered_geodesic_classics MI r L hL c hc

/-- Literal original I.3 intersecting-tuple half-power expectation estimate. -/
theorem original_intersecting_expectation
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (L : ℝ) (hL : 0≤L)
    (c : ℝ) (hc : 0<c) :
    UniformSequenceHalfPowerEstimate
      (fun _ _ X=>allShortIntersectingSimpleTupleCount T X r L) c :=
  (original_intersecting_majorant A T AC Cuts MI r L hL c hc).estimate

/-- Exact original critical_skeleton_without_global_segment type: actual
nonseparating and two-cusp-waist point measures converge jointly to the
original independent PPP laws. No new public premise is introduced. -/
theorem original_critical_skeleton
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    CriticalJointPoissonLimit T n c :=
  critical_skeleton_of_bordered_geometry A T AC Cuts
    WP.Geometry.Classical.bordered_geodesic_classics MI RG c hc n hn

end WP.V5.Stage1.OriginalIntersections
