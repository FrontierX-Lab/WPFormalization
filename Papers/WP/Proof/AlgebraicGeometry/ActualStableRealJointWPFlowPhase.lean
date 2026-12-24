import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowRate

/-! Reading the derivative of a projective frame through a local logarithm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus
open Drop.Several
open scoped ComplexConjugate

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {m : ℕ}
local notation "B" => Model m × ℂ
local notation "J₄" => Hermitian.J m
local notation "K" => prodJ (Hermitian.J m)
local notation "A₄" => ver (Model m) 1
local notation "B₄" => ver (Model m) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model m} {z : ℂ} {a : Model m × ℂ → ℂ} {f g : Model m × ℂ → ℝ}
local notation "F" => Many.leafMove a
local notation "D" => fderiv ℝ (Many.leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : Model m × ℂ → ℂ}



variable (v : Model m)
local notation "Λ" f:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

open Physical.Holonomy Physical.Holonomy.Goldman
open scoped Matrix.Norms.Elementwise

theorem phase_frame {w r : ℝ → ℂ} {u s : ℂ} (k : ℝ) (hw : 0 < (w 0).im)
    (hr : r 0 ≠ 0) (hu : HasDerivAt w u 0) (hs : HasDerivAt r s 0) :
    Jet (fun t => proj (halfFrame (w t) (branchAngle (Complex.log (r t)) (t * k))))
      (frameVelocity (w 0) u (((s / r 0).im + k) / 2)) := by
  obtain ⟨l₀,hl⟩ := log_branch hr
  let f₀ := l₀ ∘ r
  have hf : DifferentiableAt ℝ f₀ 0 :=
    ((hl.self_of_nhds.1.differentiableAt (by simp)).restrictScalars ℝ).comp _ hs.differentiableAt
  have he : (fun t => Complex.exp (f₀ t)) =ᶠ[𝓝 (0 : ℝ)] r :=
    (hs.continuousAt.eventually hl).mono (fun _ hq => hq.2)
  have hd := hf.hasDerivAt.cexp.unique (hs.congr_of_eventuallyEq he)
  have hh : HasDerivAt f₀ (s / r 0) 0 := by
    rw [show s / r 0 = deriv f₀ 0 from by
      rw [← hd, show Complex.exp (f₀ 0) = r 0 from he.self_of_nhds]
      field_simp]
    exact hf.hasDerivAt
  have ht : HasDerivAt (fun t => branchAngle (f₀ t) (t * k)) (((s / r 0).im + k) / 2) 0 := by
    have hm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hh
    have ht₀ : HasDerivAt (fun t => t * k) k 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const k
    exact (((hm.sub_const (π / 2)).add ht₀).div_const 2)
  apply (frame_jet hw hu ht).congr
  filter_upwards [(Complex.imCLM.continuous.continuousAt.comp hu.continuousAt).eventually
    (Ioi_mem_nhds hw), he, hs.continuousAt.eventually_ne hr] with t ht' ht'' hr'
  exact branch_projective ht' (ht''.trans (Complex.exp_log hr').symm) _

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
