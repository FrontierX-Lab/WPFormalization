import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPropagate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBump

/-! A puncture displacement in one chart is analytic at every translated germ. -/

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
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

include hi ho
theorem disk_image : IsOpen (φ '' D₀) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z,hz,rfl⟩
  rw [← (disk_inverse φ hi ho z hz).1]
  exact image_mem_map (isOpen_ball.mem_nhds hz)

theorem disk_chart {w : M} (hw : w ∈ φ '' D₀) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω χ₀ w := by
  obtain ⟨z,hz,rfl⟩ := hw
  obtain ⟨hm,χ,hχ,he⟩ := disk_inverse φ hi ho z hz
  apply hχ.congr_of_eventuallyEq
  rw [← hm]
  refine eventually_map.mpr ?_
  filter_upwards [he,isOpen_ball.eventually_mem hz] with y hy hy'
  exact (hi.leftInvOn_invFunOn hy').trans hy.symm

theorem slide_read (H : M → M) (χ : ℂ → ℂ) (hχ : MapsTo χ D₀ D₀)
    (hH : ∀ z ∈ D₀, H (φ z) = φ (χ z)) {a : ℂ} (ha : a ∈ D₀)
    (hb : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ χ z) : ∀ᶠ w in 𝓝 (φ a), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H w := by
  rw [← (disk_inverse φ hi ho a ha).1]
  refine eventually_map.mpr ?_
  filter_upwards [hb,isOpen_ball.eventually_mem ha] with z hz hz'
  have hl : χ₀ (φ z) = z := hi.leftInvOn_invFunOn hz'
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (φ ∘ χ ∘ χ₀) (φ z) := by
    have h₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω χ (χ₀ (φ z)) := by
      rw [hl]
      exact hz.contDiffAt.contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ ((χ ∘ χ₀) (φ z)) := by
      rw [comp_apply,hl]
      exact ho _ (hχ hz')
    exact h₂.comp _ (h₁.comp _ (disk_chart φ hi ho ⟨z,hz',rfl⟩))
  apply (hc.of_le (by simp)).congr_of_eventuallyEq
  rw [← (disk_inverse φ hi ho z hz').1]
  refine eventually_map.mpr ?_
  filter_upwards [isOpen_ball.eventually_mem hz'] with u hu
  simp only [hH _ hu,comp_apply,hi.leftInvOn_invFunOn hu]

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
