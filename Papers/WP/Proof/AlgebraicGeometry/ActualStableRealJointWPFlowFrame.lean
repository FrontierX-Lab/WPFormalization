import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDirection

/-! The moving upper half-plane frame has a jet independent of its initial phase. -/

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

def frameVelocity (w u : ℂ) (k : ℝ) : Mat :=
  let s := Real.sqrt w.im
  let L := triangular w.re s
  (L * sl 0 k + L * triangularForm s u.re (u.im / (2 * s))) * ((halfFrame w 0)⁻¹).val

theorem frame_derivative {w : ℝ → ℂ} {θ : ℝ → ℝ} {u : ℂ} {k : ℝ}
    (hw : 0 < (w 0).im) (hu : HasDerivAt w u 0) (hk : HasDerivAt θ k 0) :
    HasDerivAt (fun t => (halfFrame (w t) (θ t)).val)
      (frameVelocity (w 0) u k * (halfFrame (w 0) (θ 0)).val) 0 := by
  let s := Real.sqrt (w 0).im
  let M := triangular (w 0).re s
  have hm : (halfFrame (w 0) 0).val = M := by
    rw [halfFrame_matrix _ hw, Periods.model, show turn 0 = 1 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Periods.turn], mul_one]
  have ht : turn (θ 0) * sl 0 k = sl 0 k * turn (θ 0) := by
    rw [turn_product, mul_zero]
  have hh := model_derivative (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hu)
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hu).sqrt hw.ne')
    (Real.sqrt_pos.mpr hw).ne' hk
  have he : frameVelocity (w 0) u k * (halfFrame (w 0) (θ 0)).val =
      Goldman.Periods.model (w 0).re s (θ 0) * modelConnection s (θ 0) u.re (u.im / (2 * s)) k := by
    rw [← model_identity, halfFrame_matrix _ hw, Goldman.Periods.model, ht]
    have hi : ((halfFrame (w 0) 0)⁻¹).val * M = 1 := by
      rw [← hm, Goldman.inv_mul]
    change ((_ + _) * _) * (M * _) = M * _ + M * _ * _
    rw [mul_assoc, ← mul_assoc _ M, hi, one_mul, add_mul, mul_assoc M]
  rw [he]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [(Complex.imCLM.continuous.continuousAt.comp hu.continuousAt).eventually
    (Ioi_mem_nhds hw)] with t ht'
  exact halfFrame_matrix _ ht'

theorem frame_jet {w : ℝ → ℂ} {θ : ℝ → ℝ} {u : ℂ} {k : ℝ}
    (hw : 0 < (w 0).im) (hu : HasDerivAt w u 0) (hk : HasDerivAt θ k 0) :
    Jet (fun t => proj (halfFrame (w t) (θ t))) (frameVelocity (w 0) u k) := by
  refine ⟨fun t => halfFrame (w t) (θ t),Eventually.of_forall (fun _ => rfl),?_⟩
  intro i j
  let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact L.hasFDerivAt.comp_hasDerivAt 0 (frame_derivative hw hu hk)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
