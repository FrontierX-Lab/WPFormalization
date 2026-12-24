import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesRadial

/-! The product of a primitive with the differential of a radial cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile

variable {r : ℝ} {f g : ℂ → ℝ}

def primitive (r : ℝ) (g f : ℂ → ℝ) (v z : ℂ) :=
  (ball (0 : ℂ) r).indicator (dir v g * f) z

theorem primitive_in {z : ℂ} (h : z ∈ ball (0 : ℂ) r) (v : ℂ) :
    primitive r g f v =ᶠ[𝓝 z] dir v g * f := by
  filter_upwards [isOpen_ball.mem_nhds h] with y hy using indicator_of_mem hy _

theorem primitive_flat {z : ℂ} {c : ℝ} (h : g =ᶠ[𝓝 z] fun _ => c) (v : ℂ) :
    primitive r g f v =ᶠ[𝓝 z] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  by_cases he : y ∈ ball (0 : ℂ) r <;> simp [primitive, he, dir, hy.fderiv_eq]

theorem primitive_out (h : ∀ z ∈ sphere (0 : ℂ) r, g =ᶠ[𝓝 z] 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) r) (v : ℂ) :
    primitive r g f v =ᶠ[𝓝 z] 0 := by
  by_cases hm : z ∈ closedBall (0 : ℂ) r
  · have he : z ∈ sphere (0 : ℂ) r := (mem_closedBall.mp hm).antisymm
      (not_lt.mp (fun h' => hz (mem_ball.mpr h')))
    exact primitive_flat (c := 1) (h z he) v
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hm] with y hy
  exact indicator_of_notMem (fun h' => hy (ball_subset_closedBall h')) _

theorem primitive_smooth (hg : ContDiff ℝ ∞ g)
    (h₀ : g =ᶠ[𝓝 (0 : ℂ)] 0)
    (h : ∀ z ∈ sphere (0 : ℂ) r, g =ᶠ[𝓝 z] 1)
    (hf : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ContDiffAt ℝ ∞ f z) (v : ℂ) :
    ContDiff ℝ ∞ (primitive r g f v) ∧ HasCompactSupport (primitive r g f v) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · by_cases hn : z = 0
      · subst z
        exact contDiffAt_const.congr_of_eventuallyEq (primitive_flat (c := 0) h₀ v)
      exact ((smooth_dir hg v).contDiffAt.mul (hf z hz hn)).congr_of_eventuallyEq
        (primitive_in hz v)
    exact contDiffAt_const.congr_of_eventuallyEq (primitive_out h hz v)
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r)
  intro z hz
  exact indicator_of_notMem (fun h' => hz (ball_subset_closedBall h')) _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
