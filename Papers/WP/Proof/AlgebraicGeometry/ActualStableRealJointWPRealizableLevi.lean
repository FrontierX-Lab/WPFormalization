import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableAlgebraizes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviOrientation

/-! The zero-dimensional quotient is a singleton and semipositive curvature fixes orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)


theorem algebraizes_zero (hd : d₀ = 0) : AlgebraizesSurfaces h := by
  obtain ⟨Y,hY⟩ := some_smooth h
  obtain ⟨r,hr⟩ := uniformizes h Y
  intro s
  apply Realizable.change h (r := r) ⟨Y,hY,hr⟩
  suffices h' : toMarkedClass r = toMarkedClass s from congrArg (forgetMarking (Pₙ) 0) h'
  apply (Fₙ).chart.injective
  apply Subtype.ext
  have he : IsEmpty (Fin (pantsDimension g n)) := by
    change IsEmpty (Fin d₀)
    rw [hd]
    infer_instance
  exact Subsingleton.elim _ _

theorem semipositive_liouville (N : Scalar h 0) (i : Iₙ) {x : V} (hx : x ∈ smoothOpen h i)
    (hp : Semipositive N i x) : 0 ≤ liouville (N.metrics.curvature 0 i x) := by
  apply PositiveLevi.nonneg
  · intro u v
    rw [N.curvature_apply i hx,N.curvature_apply i hx,N.levi_rotate i hx]
  intro v
  rw [N.curvature_apply i hx]
  exact hp v

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
