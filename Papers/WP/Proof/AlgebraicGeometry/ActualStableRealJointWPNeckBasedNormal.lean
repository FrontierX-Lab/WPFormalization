import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedTransfers
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! Locally expanding domains yield a single joint normal limit on the disk. -/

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


theorem disk_normal_limit (f : I → ℂ → ℂ) (hf : ∀ j z, ‖f j z‖ < 1)
    (ha : ∀ r : ℝ, r < 1 → ∀ᶠ j in L, DifferentiableOn ℂ (f j) (ball 0 r)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g B₁ ∧ (∀ z ∈ B₁, ‖g z‖ ≤ 1) ∧
      ∀ {w : I → ℂ} {z}, z ∈ B₁ → Tendsto w L (𝓝 z) →
        Tendsto (fun j => f j (w j)) L (𝓝 (g z)) := by
  have hp (z : ℂ) : ∃ c ∈ closedBall (0 : ℂ) 1, Tendsto (fun j => f j z) L (𝓝 c) :=
    compact_limit l (isCompact_closedBall _ _) (Eventually.of_forall fun j =>
      mem_closedBall_zero_iff.mpr (hf j z).le)
  choose g hg ht using hp
  have hj (z : ℂ) (hz : z ∈ B₁) : Tendsto (fun p : I × ℂ => f p.1 p.2)
      (L ×ˢ 𝓝 z) (𝓝 (g z)) := by
    obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hz)
    obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr))
    apply Brody.joint (r := s / 2) (B := 1) (by positivity) _ (ht z)
    rw [show 2 * (s / 2) = s by ring]
    exact (ha r hr').mono fun j h => ⟨h.mono hs',fun w _ => (hf j w).le⟩
  have hd : DifferentiableOn ℂ g B₁ := by
    intro z hz
    obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hz)
    have hu : TendstoLocallyUniformlyOn f g L (ball 0 r) :=
      Brody.uniformly isOpen_ball fun w hw => hj w (ball_subset_ball hr'.le hw)
    exact ((hu.differentiableOn (ha r hr') isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr))).differentiableWithinAt
  exact ⟨g,hd,fun z _ => mem_closedBall_zero_iff.mp (hg z),fun {_ _} hz hw =>
    (hj _ hz).comp (tendsto_id.prodMk hw)⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
