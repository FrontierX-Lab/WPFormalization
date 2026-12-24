import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget

/-! ONE UNINHABITED ordinary density/trace target on a finite period-one
cylinder. No extension energy, uniform constant, collar width, Neumann gap,
minmax or star comparison occurs in this independent classical TYPE. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The same given weak H1 function and derivative representatives admit true
global C1 periodic approximation, simultaneously with both L2 boundary traces.
Only cell L2 is assumed: the full infinite angular strip is LOCAL weak H1. -/
def CylinderH1DensityTarget : Prop :=
  ∀ lo hi : ℝ, lo < hi → ∀ f gx gy : Plane → ℂ,
    WeakGradientOn (openCylinder lo hi) f gx gy →
    cylinderPeriodic f → cylinderPeriodic gx → cylinderPeriodic gy →
    MemLp f 2 (cylinderMeasure lo hi) →
    MemLp gx 2 (cylinderMeasure lo hi) →
    MemLp gy 2 (cylinderMeasure lo hi) →
    ∃ leftTrace rightTrace : ℝ → ℂ,
      hasCylinderH1Traces lo hi f gx gy leftTrace rightTrace

end WP.V5.Stage1.FermiCollar.ClassicalTargets
