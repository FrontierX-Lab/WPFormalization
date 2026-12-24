import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalFrameAnalytic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalDiskWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreAtlasMetric

/-! The actual hyperbolic metric is smooth on every genus-zero marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x


open SmoothCurves
variable (i : Index (families (stable_count (qₙ + 1))))
local notation "Y" u:max => Pieces.curve (domains h₅) i u

local notation "V₀" => genusZero_uniformizes h₄

theorem univ_analytic (x : V₅) (hx : x ∈ valid h₅ i) :
    ∃ f : V₅ → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      ∃ _ : Smooth (Y y).prestable.projection,
        normalizedScale (Y y) (fibreFrame ((domains h₅ i).coordinates.point y)
          ((domains h₅ i).frames 0)) = f y := by
  let C := (domains h₅ i).coordinates
  let F := (domains h₅).family i
  let _ := (domains h₅ i).affine
  have h := hx.1
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact algebraic_scale F.ground F.family C.point x (C.analytic _ h)
    ((C.isOpen.eventually_mem h).mono fun _ he => C.ground_eq he)
    (marked_smooth_fibre h₅ i hx) ((domains h₅ i).frames 0)

theorem square_smooth (x : V₅) (hx : x ∈ valid h₅ i) :
    ContDiffAt ℝ ∞ (Drop.hyperbolicSquare h₄ V₀ i) x := by
  obtain ⟨G, H, hg, hd, hg₀, hH, hh⟩ := disk_family i hx
  obtain ⟨f, hf, he⟩ := univ_analytic i x hx
  let R : V₅ → ℝ := fun y =>
    1 / (4 * (‖deriv (H y) 0‖ ^ 2 * ((‖deriv G 0‖ ^ 2)⁻¹ * ‖f y‖ ^ 2)))
  have hR : Drop.hyperbolicSquare h₄ V₀ i =ᶠ[𝓝 x] R := by
    filter_upwards [he, hh] with y hy hy'
    obtain ⟨hs, hfy⟩ := hy
    obtain ⟨hq₀, hq, hn, _, ht⟩ := hy'
    unfold R
    rw [Drop.square_read, ← hfy]
    exact disk_weight _ _ hg hd hg₀ hq hn hq₀ ht
  have hf' : ContDiffAt ℝ ∞ f x := hf.restrictScalars.contDiffAt
  have hm : f x ≠ 0 := by
    obtain ⟨hs, hfx⟩ := he.self_of_nhds
    rw [← hfx]
    exact normalizedScale_ne _ _
  have hn := hh.self_of_nhds.2.2.1
  have hr : ContDiffAt ℝ ∞ R x :=
    contDiffAt_const.div (contDiffAt_const.mul
      (hH.mul (contDiffAt_const.mul (hf'.norm_sq (𝕜 := ℂ))))) (by positivity)
  exact hr.congr_of_eventuallyEq hR

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
