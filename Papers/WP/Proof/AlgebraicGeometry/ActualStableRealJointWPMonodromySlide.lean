import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyChange

/-! The developing frame along a horizontal deformation in physical orientation. -/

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

def slide (J : X →L[ℝ] X) (g : X × ℂ → ℂ) (x v : X) (p : ℂ) (t : ℝ) : X × ℂ :=
  (x + t • v, p + t • lift W₀ (basePair J v) (asComplex (fibreLog g)) (x, p))

def markedPath (J : X →L[ℝ] X) (g : X × ℂ → ℂ) (x v : X) (p : ℂ) (t : ℝ) :=
  markedFrame g (slide J g x v p t)
    (t * (dz W₀ (lift W₀ (basePair J v) (asComplex (fibreLog g))) (x, p)).im)

theorem slide_zero (g : X × ℂ → ℂ) (x v : X) (p : ℂ) :
    Tendsto (slide J g x v p) (𝓝 0) (𝓝 (x, p)) := by
  have h : Continuous (slide J g x v p) := by unfold slide; fun_prop
  simpa [slide] using h.tendsto (0 : ℝ)

theorem markedPath_intrinsic (h : ∀ᶠ y in 𝓝 (x, p), RegularMap g y) (v : X) :
    markedPath J g x v p =ᶠ[𝓝 0] reflectingPSL ∘ intrinsicPath J g x id v p := by
  have he : asComplex (fibreLog g) =ᶠ[𝓝 (x, p)] asComplex (poincareLog g) :=
    (show fibreLog g =ᶠ[𝓝 (x, p)] poincareLog g from
      h.mono fun _ hy => fibreLog_regular hy).fun_comp Complex.ofReal
  have hl := lift_germ he W₀ (basePair J v)
  have hd := (dz_germ W₀ hl).self_of_nhds
  filter_upwards [(slide_zero J g x v p).eventually h] with t ht
  have hk : dz W₀ g (slide J g x v p t) =
      deriv (fibreMap g (slide J g x v p t)) (slide J g x v p t).2 :=
    (vertical_hol ht.1 ht.2.2.1).2
  rw [markedPath, markedFrame, ← hk, hd, orientedFrame, mirror_proj]
  unfold slide
  rw [hl.self_of_nhds]
  rfl


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
