import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyProjective
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreArea

/-! Branch values and projective frames at a point of the moving half-plane. -/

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

def fibreLog (g : X × ℂ → ℂ) (y : X × ℂ) := Filling.branchLog (fibreMap g y) y.2

def markedFrame (g : X × ℂ → ℂ) (y : X × ℂ) (t : ℝ) :=
  proj (orientedFrame (g y) (branchAngle (Complex.log (deriv (fibreMap g y) y.2)) t))

theorem fibreLog_regular {y : X × ℂ} (h : RegularMap g y) :
    fibreLog g y = poincareLog g y := by
  rw [poincareLog, (vertical_hol h.1 h.2.2.1).2]
  rfl

theorem markedFrame_change {y : X × ℂ} (hg : RegularMap g y) (A : SL₂)
    (he : fibreMap h y =ᶠ[𝓝 y.2] mobiusComplex A ∘ fibreMap g y) :
    fibreLog h y = fibreLog g y ∧ ∀ t, markedFrame h y t = proj A * markedFrame g y t := by
  have hp : h y = mobiusComplex A (g y) := he.self_of_nhds
  have hM := (mobius_derivative A (z := fibreMap g y y.2) hg.2.1).1
  have hd : deriv (fibreMap h y) y.2 =
      deriv (mobiusComplex A) (g y) * deriv (fibreMap g y) y.2 :=
    he.deriv_eq.trans (deriv_comp y.2 hM hg.2.2.1)
  refine ⟨?_, fun t => ?_⟩
  · rw [fibreLog, fibreLog_regular hg, Filling.branchLog, hd]
    have hh := mobius_pull A hg.pull
    have h₁ : 0 < (h y).im := hp.symm ▸ hh.1
    have h₂ := hh.2.2
    rw [deriv_comp y.2 hM hg.2.2.1] at h₂
    change Real.log (Complex.normSq (deriv (mobiusComplex A) (g y) *
      deriv (fibreMap g y) y.2) / (2 * (h y).im ^ 2)) = _
    change 2 * Real.exp (poincareLog g y) * (mobiusComplex A (g y)).im ^ 2 =
      Complex.normSq (deriv (mobiusComplex A) (g y) * deriv (fibreMap g y) y.2) at h₂
    rw [← hp] at h₂
    rw [← h₂, mul_right_comm, mul_div_cancel_left₀ _ (by positivity), Real.log_exp]
  rw [markedFrame, hp, hd]
  exact oriented_projective A hg.2.1 hg.2.2.2 t


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
