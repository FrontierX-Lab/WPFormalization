import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanGraphVelocity

/-! Split a graph velocity into its two partial derivatives. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E × ℝ → BorderedWP.MarkedRepresentation P L} {x : E} {s : ℝ}


theorem split_velocity (hW : Regular W (x, s)) {t : E → ℝ}
    (ht : ContDiffAt ℝ 1 t x) (h₀ : t x = s)
    (hu : Regular (fun y => W (y, t y)) x)
    (hv : Regular (fun y => W (y, s)) x) {c : ℝ → Raw}
    (he : ∀ r, W (x, s + r) = c r) (hc : Regular c 0) (v : E) :
    velocity hu v = velocity hv v + (fderiv ℝ t x v) • velocity hc 1 := by
  let d := fderiv ℝ t x v
  have h₁ := graph_velocity hW ht h₀ hu v
  have h₂ : velocity hv v = velocity hW (v, 0) := by
    have h := graph_velocity hW (t := fun _ => s) contDiffAt_const rfl hv v
    rw [fderiv_const_apply] at h
    exact h
  have h₃ := vertical_velocity hW he hc
  have hd : (v, d) = (v, 0) + d • ((0, 1) : E × ℝ) := by simp
  calc
    velocity hu v = velocity hW (v, d) := h₁
    _ = velocity hW ((v, 0) + d • ((0, 1) : E × ℝ)) := congrArg (velocity hW) hd
    _ = velocity hW (v, 0) + d • velocity hW (0, 1) := by
      rw [VelocityParameter.velocity_add, VelocityParameter.velocity_smul]
    _ = _ := congrArg₂ (· + ·) h₂.symm (congrArg (d • ·) h₃.symm)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
