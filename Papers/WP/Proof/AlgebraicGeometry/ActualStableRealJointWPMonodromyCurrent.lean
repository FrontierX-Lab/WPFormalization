import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyDrift

/-! The physical Maurer–Cartan derivative of the moving marked frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
local notation "SL₂" => SL(2, ℝ)

open Pieces.Moving
variable {d : ℕ} {x v : Model d} {p : ℂ} {g h : Model d × ℂ → ℂ}
local notation "W₀" => (ver (Model d) 1, ver (Model d) Complex.I)
local notation "X" => Model d

variable (J : Model d →L[ℝ] Model d)

def markedCurrent (J : X →L[ℝ] X) (g : X × ℂ → ℂ) (x v : X) (p : ℂ) : Mat :=
  mirror (velocityField (intrinsicPath J g x id v) p)

theorem marked_current (h : ∀ᶠ y in 𝓝 (x, p), RegularMap g y) :
    ∃ m : PSL2, ∀ v, Jet (markedPath J g x v p) (markedCurrent J g x v p) ∧
      ContDiffAt ℝ ∞ (markedCurrent J g x v) p ∧
      ∀ w, fderiv ℝ (markedCurrent J g x v) p w =
        mirror (act m (deformation J (poincareLog g) v (x, p) w)) := by
  obtain ⟨m, hm⟩ := intrinsic_derivative (q := id) J
    (Eventually.of_forall fun _ => contDiffAt_id) h
  refine ⟨m, fun v => ?_⟩
  obtain ⟨hj, hs, hd⟩ := hm v
  let L := mirror.toContinuousLinearMap
  have he : markedCurrent J g x v = L ∘ velocityField (intrinsicPath J g x id v) := rfl
  refine ⟨(mirror_jet hj).congr (markedPath_intrinsic J h v).symm,
    L.contDiff.contDiffAt.comp p hs, fun w => ?_⟩
  rw [he, fderiv_comp p L.differentiableAt (hs.differentiableAt (by simp)), L.fderiv,
    ContinuousLinearMap.comp_apply, hd, fderiv_id]
  rfl

theorem marked_wedge (h : ∀ᶠ y in 𝓝 (x, p), RegularMap g y) (u v : X) :
    traceWedge (fderiv ℝ (markedCurrent J g x u) p) (fderiv ℝ (markedCurrent J g x v) p) =
      traceWedge (deformation J (poincareLog g) u (x, p))
        (deformation J (poincareLog g) v (x, p)) := by
  obtain ⟨m, hm⟩ := marked_current J h
  rw [traceWedge, (hm u).2.2, (hm v).2.2, (hm u).2.2, (hm v).2.2, mirror_trace,
    mirror_trace, trace_act, trace_act]
  rfl


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
