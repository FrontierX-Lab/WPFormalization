import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskOpen

/-! The planar chart of a genuine finite holomorphic disk has positive oriented degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open OpenPartialHomeomorph IsManifold
local notation "D₀" => ball (0 : ℂ) 1
local notation "b₀" => (univUnitBall : OpenPartialHomeomorph ℂ ℂ)

variable [ChartedSpace ℂ M]
variable (hι : InjOn φ (ball (0 : ℂ) 1))
    (hω : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
variable (F : ℍ ≃ₜ ℍ) (ho : IsotopicToIdentity F)
    (ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))

omit [T2Space M] in
include ho ha hι hω in
theorem disk_positive (γ : ℂ → ℍ)
    (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0) {δ : ℝ} (hδ : 0 < δ) (hi : InjOn γ (ball 0 δ))
    (hz : p (γ 0) ∈ φ '' D₀) : positive (invFun (φ ∘ b₀) ∘ p ∘ γ) := by
  obtain ⟨z,hm,he⟩ := hz
  obtain ⟨hmap,χ,hχ,hid⟩ := disk_inverse φ hι hω z hm
  let U := {x : ℂ | x ∈ D₀ ∧ χ (φ x) = x}
  have hu : U ∈ 𝓝 z := (isOpen_ball.eventually_mem hm).and hid
  have hv : φ '' U ∈ 𝓝 (p (γ 0)) := by
    rw [← he,← hmap]
    exact image_mem_map hu
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω χ (p (γ 0)) := he ▸ hχ
  have hh : InjOn χ (φ '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg φ (hx.2.symm.trans (h.trans hy.2))
  have hp := read_positive E F ho ha χ γ hγ hδ hi hc ⟨_,hv,hh⟩
  have hb : χ (p (γ 0)) ∈ D₀ := by
    rw [← he,show χ (φ z) = z from hid.self_of_nhds]
    exact hm
  have ht := (E.continuous.comp (projection_local R).continuous).continuousAt.comp hγ.continuousAt
  refine positive_at (positive_expand hp hb
    (hc.continuousAt.comp (f := p ∘ γ) ht)) ?_
  filter_upwards [ht.preimage_mem_nhds hv] with w hw
  obtain ⟨x,hx,hx'⟩ := hw
  change φ x = p (γ w) at hx'
  change (b₀).symm (χ (p (γ w))) = invFun (φ ∘ b₀) (p (γ w))
  rw [← hx',hx.2]
  have h₀ : (φ ∘ b₀) ((b₀).symm x) = φ x := congrArg φ ((b₀).right_inv hx.1)
  exact (leftInverse_invFun (open_plane φ hι hω).injective _).symm.trans
    (congrArg (invFun (φ ∘ b₀)) h₀)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
