import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkLiftData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidualWeak

/-! The family of lifted motions solves a real-analytic family of disk equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



open MeasureTheory WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped ENNReal
local notation "𝔻₀" => ball (0 : ℂ) 1

local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

variable {ψ : ℂ → M} (hψ : OrdinaryDisk ψ)
local notation "D₁" => D₀ ∩ ψ ⁻¹' (φ '' D₀)
local notation "g₀" => χ₀ ∘ ψ


variable {K : Set ℂ} (hk : IsClosed (φ '' K)) (hd : K ⊆ ball (0 : ℂ) 1)
    {f : ℂ → ℂ} (hs : HasCompactSupport f) (hc : ContDiff ℝ 1 f)

local notation "S₀" => D₀ ∩ ψ ⁻¹' (φ '' K)

include hψ hk hi ho hd hs hc in
theorem solve_motion {T : ℂ → M ≃ₜ M} {L : ℂ → ℂ → ℂ}
    (h₀ : ψ 0 ∉ φ '' K) (hT : ∀ t, EqOn (T t) id (φ '' K)ᶜ)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ D₀, T t (φ z) = φ (z + t * f z) ∧ z + t * f z ∈ D₀)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), Lifted (T t) (L t) ψ) :
    ∃ (μ : ℂ → Coeff) (r : ℝ), AnalyticAt ℝ μ 0 ∧ μ 0 = 0 ∧ 0 < r ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ t z = 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), diskSolution (L t) (μ t) r := by
  have hb := off_open φ hψ hk
  have hm : MeasurableSet S₀ := by
    have ha : S₀ = D₀ \ (D₀ \ S₀) := by
      ext z
      simp only [Set.mem_sdiff,mem_inter_iff,mem_preimage]
      tauto
    rw [ha]
    exact isOpen_ball.measurableSet.diff hb.measurableSet
  have hsub : S₀ ⊆ D₁ := fun _ h => ⟨h.1,image_mono hd h.2⟩
  obtain ⟨μ,ha,hz,hμ⟩ := local_cover hm hsub (region_open φ hi ho hψ)
    (region_regular φ hi ho hψ) hs hc
  have hu : (0 : ℂ) ∈ D₀ \ S₀ := ⟨mem_ball_self one_pos,fun h => h₀ h.2⟩
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp (hb.mem_nhds hu)
  refine ⟨μ,r,ha,hz,hr,?_,?_⟩
  · filter_upwards [hμ] with t ht
    filter_upwards [ht] with z hv hw using hv.2 (hb' hw).2
  filter_upwards [he,hL,hμ] with t ht ht' hm'
  have hf (z) (h : z ∈ D₀ \ S₀) := off_regular φ hψ hk ht' (hT t) h
  have hv (z) (h : z ∈ ball (0 : ℂ) r) := (hf z (hb' h)).differentiableAt
  obtain ⟨u,hu⟩ := ht'.2.2
  refine ⟨?_,ht'.2.1,?_,hv,?_,u,hu⟩
  · filter_upwards [hm'] with z h hz'
    by_cases hx : z ∈ S₀
    · exact (on_regular φ hi ho hψ hc ht' ht (hsub hx)).2 _ (h.1 hx)
    rw [h.2 hx,zero_mul]
    exact (plane_holomorphic (hf z ⟨hz',hx⟩).differentiableAt).2
  · intro z hz'
    by_cases hx : z ∈ S₀
    · exact (on_regular φ hi ho hψ hc ht' ht (hsub hx)).1
    exact (hf z ⟨hz',hx⟩).contDiffAt.restrict_scalars ℝ
  have hh : DifferentiableOn ℂ (L t) (ball 0 r) := fun z h =>
    (hv z h).differentiableWithinAt
  exact Uniformization.deriv_ne_zero_of_injOn
    (hh.analyticOnNhd isOpen_ball 0 (mem_ball_self hr))
    (ball_mem_nhds _ one_pos) (homeo_at hu).2.2

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
