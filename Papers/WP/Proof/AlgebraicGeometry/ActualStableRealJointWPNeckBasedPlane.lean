import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! A compact bound on the image of a single point rules out all boundary limits. -/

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

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

local notation "B₁" => Metric.ball (0 : ℂ) 1
local notation "I₀" => UpperHalfPlane.I

variable {I : Type} (l : Ultrafilter I)
local notation "L" => (l : Filter I)


theorem based_plane_limit (f : I → ℍ → ℍ)
    (ha : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L,
      ∀ z ∈ K, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f j) z)
    {D : Set ℍ} (hd : IsCompact D) (hc : ∀ᶠ j in L, f j I₀ ∈ D) :
    ∃ U : ℍ → ℍ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ U ∧
      ∀ {w : I → ℍ} {z}, Tendsto w L (𝓝 z) → Tendsto (fun j => f j (w j)) L (𝓝 (U z)) := by
  let F (j : I) := diskRead 1 ∘ f j ∘ diskLift 1
  have hs (r : ℝ) (hr : r < 1) : ∀ᶠ j in L, DifferentiableOn ℂ (F j) (ball 0 r) := by
    have ht : ContinuousOn (diskLift 1) (closedBall (0 : ℂ) r) :=
      fun _ hz => (diskLift_smooth _ (closedBall_subset_ball hr hz)).continuousAt.continuousWithinAt
    filter_upwards [ha _ ((isCompact_closedBall _ _).image_of_continuousOn ht)] with j hj z hz
    have hf := (hj _ (mem_image_of_mem _ (ball_subset_closedBall hz))).comp z
      (diskLift_smooth _ (ball_subset_ball hr.le hz))
    exact ((diskRead_smooth 1 _).comp z hf).contDiffAt.differentiableAt
      (by simp) |>.differentiableWithinAt
  obtain ⟨g,hg,hb,ht⟩ := disk_normal_limit l F
    (fun _ _ => mem_ball_zero_iff.mp (diskRead_mem _ _)) hs
  obtain ⟨a,_,h₀⟩ := compact_limit l (u := fun j => f j I₀) hd hc
  have hy : g (diskRead 1 I₀) = diskRead 1 a := by
    have hy' := ht (diskRead_mem 1 I₀) tendsto_const_nhds
    have ht' : diskLift 1 (diskRead 1 I₀) = I₀ := by
      simpa only [inv_one] using diskLift_read 1 I₀
    simp only [F,Function.comp_apply,ht'] at hy'
    exact tendsto_nhds_unique hy' ((diskRead_smooth 1 a).continuousAt.tendsto.comp h₀)
  have hin (z : ℂ) (hz : z ∈ B₁) : g z ∈ B₁ := by
    rw [mem_ball_zero_iff]
    by_contra! hbad
    have hm : IsMaxOn (norm ∘ g) B₁ z := fun w hw => (hb w hw).trans hbad
    have h' : ‖g (diskRead 1 I₀)‖ = ‖g z‖ :=
      Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball _ _).isPreconnected
        isOpen_ball hg hz hm (diskRead_mem 1 I₀)
    rw [hy] at h'
    exact (mem_ball_zero_iff.mp (diskRead_mem 1 a)).not_ge (h'.symm ▸ hbad)
  refine ⟨diskLift 1 ∘ g ∘ diskRead 1,fun z => ?_,?_⟩
  · have hg' : ContDiffAt ℂ ∞ g (diskRead 1 z) :=
      (hg.analyticAt (isOpen_ball.mem_nhds (diskRead_mem 1 z))).contDiffAt
    exact (diskLift_smooth 1 (hin _ (diskRead_mem 1 z))).comp z
      (hg'.contMDiffAt.comp z (diskRead_smooth 1 z))
  intro w z hw
  have hl := ht (diskRead_mem 1 z) ((diskRead_smooth 1 z).continuousAt.tendsto.comp hw)
  have hn := (diskLift_smooth 1 (hin _ (diskRead_mem 1 z))).continuousAt.tendsto.comp hl
  have hi (v : ℍ) : diskLift 1 (diskRead 1 v) = v := by
    simpa only [inv_one] using diskLift_read 1 v
  simpa only [Function.comp_def,F,hi] using hn

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
