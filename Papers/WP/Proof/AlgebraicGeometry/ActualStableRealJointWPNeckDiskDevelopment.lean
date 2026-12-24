import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskIsotopy

/-! The actual developed covering induces a positive coordinate in every regular disk. -/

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

variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
variable (F : ℍ ≃ₜ ℍ) (ho : IsotopicToIdentity F)
    (ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))

omit [T2Space M] [IsManifold 𝓘(ℂ) ∞ M] in
include ho ha in
theorem read_positive (χ : M → ℂ) (γ : ℂ → ℍ)
    (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0) {δ : ℝ} (hδ : 0 < δ) (hi : InjOn γ (ball 0 δ))
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω χ (p (γ 0)))
    (hu : ∃ U ∈ 𝓝 (p (γ 0)), InjOn χ U) : positive (χ ∘ p ∘ γ) := by
  let z := F (γ 0)
  let Y := p ∘ F.symm
  have hz : Y z = p (γ 0) := congrArg (p) (F.symm_apply_apply _)
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω UpperHalfPlane.ofComplex (z : ℂ) :=
    UpperHalfPlane.contMDiffAt_ofComplex z.im_pos
  let v := Y ∘ UpperHalfPlane.ofComplex
  have he : v (z : ℂ) = p (γ 0) := (congrArg Y (UpperHalfPlane.ofComplex_apply z)).trans hz
  have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v (z : ℂ) :=
    (ha _).comp _ (hd.of_le (by simp))
  let g := χ ∘ v
  have hg : ContDiffAt ℂ 1 g (z : ℂ) :=
    ((hc.of_le (show ∞ ≤ ω by simp)).comp_of_eq hv he).contDiffAt.of_le (by simp)
  let V := {w | ContDiffAt ℂ 1 g w}
  have ht : V ∈ 𝓝 (z : ℂ) := hg.eventually (by simp)
  have h : AnalyticAt ℂ g (z : ℂ) :=
    DifferentiableOn.analyticAt (s := V) (fun _ hw =>
      ((show ContDiffAt ℂ 1 g _ from hw).differentiableAt one_ne_zero).differentiableWithinAt) ht
  obtain ⟨U,hU,hχ⟩ := hu
  obtain ⟨b,hb,hb'⟩ := ((E.isLocalHomeomorph.comp
    (projection_local R)).comp F.symm.isLocalHomeomorph) z
  have hn : deriv g (z : ℂ) ≠ 0 := by
    have hu' : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
      Complex.continuous_im.continuousAt (lt_mem_nhds z.im_pos)
    have hb'' : b.source ∈ 𝓝 (UpperHalfPlane.ofComplex (z : ℂ)) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact b.open_source.mem_nhds hb
    rw [← he] at hU
    apply Uniformization.deriv_ne_zero_of_injOn h
      (inter_mem (hv.continuousAt.preimage_mem_nhds hU)
        (inter_mem (hd.continuousAt.preimage_mem_nhds hb'') hu'))
    intro x hx y hy heq
    have hxy : Y (UpperHalfPlane.ofComplex x) = Y (UpperHalfPlane.ofComplex y) :=
      hχ hx.1 hy.1 heq
    change Y = b at hb'
    rw [hb'] at hxy
    have hh := b.injOn hx.2.1 hy.2.1 hxy
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hx.2.2,
      UpperHalfPlane.ofComplex_apply_of_im_pos hy.2.2] at hh
    exact congrArg UpperHalfPlane.coe hh
  have ht' := plane_isotopy F ho γ hγ hδ hi
  have hj : ContinuousAt (fun u => (F (γ u) : ℂ)) 0 :=
    UpperHalfPlane.continuous_coe.continuousAt.comp (F.continuous.continuousAt.comp hγ.continuousAt)
  refine positive_at (positive_change ht' hj h.differentiableAt.hasDerivAt hn
    (h.eventually_analyticAt.mono fun _ h => h.continuousAt)) ?_
  filter_upwards with w
  simp only [g,v,Y,Function.comp_apply,UpperHalfPlane.ofComplex_apply,F.symm_apply_apply]

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
