import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskTwo

/-! The normalized disk germ retains the actual oriented local degree. -/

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

theorem positive_at {f g : ℂ → ℂ} (hf : positive f) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    positive g := by
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [hf, Ioo_mem_nhdsGT hε] with r hr hr'
  have h : (fun z : Circle => f (z * (r:ℂ)) - f 0) =
      fun z : Circle => g (z * (r:ℂ)) - g 0 := by
    funext z
    rw [he.self_of_nhds,hu (y := (z : ℂ) * r)]
    simpa only [dist_zero_right,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,
      Real.norm_of_nonneg hr'.1.le] using hr'.2
  exact (show ∀ a b : Circle → ℂ, a = b →
      (∃ (hc : Continuous a) (hn : ∀ z, a z ≠ 0), turn a hc hn = 1) →
       ∃ (hc : Continuous b) (hn : ∀ z, b z ≠ 0), turn b hc hn = 1 from
    fun _ _ e h => e ▸ h) _ _ h hr

variable (hpos : ∀ γ : ℂ → ℍ, γ 0 = a.axis 0 →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 → (∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) →
    positive (invFun φ ∘ (E ∘ referenceProjection R) ∘ γ))

omit [T2Space M] in
include hφ hpos in
theorem frame_positive (h : E (referenceProjection R (a.axis 0)) ∈ range φ)
    (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hK : IsCompact K) (hH : EqOn H id Kᶜ)
    (γ : ℂ → ℍ) (h₀ : γ 0 = a.axis 0)
    (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0) (hi : ∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) :
    positive (invFun (φ ∘ H.symm) ∘ p ∘ γ) := by
  refine positive_at (positive_frame (hpos γ h₀ hγ hi) H hK hH) ?_
  have hm := (E.continuous.comp (projection_local R).continuous).continuousAt.comp
    hγ.continuousAt
  have hn : p (γ 0) ∈ range φ := h₀.symm ▸ h
  filter_upwards [hm.eventually (hφ.isOpen_range.eventually_mem hn)] with z hz
  obtain ⟨u,hu⟩ := hz
  change φ u = p (γ z) at hu
  change H (invFun φ (p (γ z))) = invFun (φ ∘ H.symm) (p (γ z))
  rw [← hu,leftInverse_invFun hφ.injective]
  have he : (φ ∘ H.symm) (H u) = φ u := congrArg φ (H.symm_apply_apply _)
  exact (leftInverse_invFun (hφ.injective.comp H.symm.injective) (H u)).symm.trans
    (congrArg (invFun (φ ∘ H.symm)) he)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
