import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskExpansion

/-! Injective holomorphic unit plots yield embedded planar neighbourhoods. -/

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

omit [T2Space M] in
include hι hω in
theorem disk_inverse (z : ℂ) (hz : z ∈ D₀) :
    map φ (𝓝 z) = 𝓝 (φ z) ∧ ∃ χ : M → ℂ,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω χ (φ z) ∧ χ ∘ φ =ᶠ[𝓝 z] id := by
  let e := chartAt ℂ (φ z)
  have hm : φ z ∈ e.source := mem_chart_source ℂ _
  have hu := (contMDiffAt_iff.mp (hω z hz)).2
  change ContDiffWithinAt ℂ ω (e ∘ φ) (range (𝓘(ℂ) : ℂ → ℂ)) z at hu
  have he := (hu.contDiffAt (by simp)).analyticAt
  have hv := (hω z hz).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hm)
  have hn : deriv (e ∘ φ) z ≠ 0 :=
    Uniformization.deriv_ne_zero_of_injOn he (inter_mem (isOpen_ball.mem_nhds hz) hv)
      (fun _ hx _ hy h => hι hx.1 hy.1 (e.injOn hx.2 hy.2 h))
  have hi : e.symm ∘ (e ∘ φ) =ᶠ[𝓝 z] φ := Eventually.mono hv fun _ h => e.left_inv h
  constructor
  · rw [← Filter.map_congr hi,← map_map,he.hasStrictDerivAt.map_nhds_eq hn,
      Function.comp_apply,e.symm.map_nhds_eq (e.map_source hm),e.left_inv hm]
  let g := e ∘ φ
  let l := HasStrictDerivAt.localInverse g (deriv g z) z he.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ l (g z) := he.analyticAt_localInverse hn
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω l (e (φ z)) := hl.contDiffAt.contMDiffAt
  refine ⟨l ∘ e,hd.comp _ ?_,he.hasStrictDerivAt.eventually_left_inverse hn⟩
  refine contMDiffAt_iff.mpr ⟨e.continuousAt hm,?_⟩
  change ContDiffWithinAt ℂ ω (e ∘ e.symm) (range (𝓘(ℂ) : ℂ → ℂ)) (e (φ z))
  refine ContDiffAt.contDiffWithinAt (contDiffAt_id.congr_of_eventuallyEq ?_)
  exact (e.open_target.eventually_mem (e.map_source hm)).mono fun _ h => e.right_inv h

omit [T2Space M] in
include hι hω in
theorem open_plane : _root_.Topology.IsOpenEmbedding (φ ∘ b₀) := by
  have hm (z : ℂ) : (b₀) z ∈ D₀ := (b₀).map_source (mem_univ z)
  refine _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun z =>
      (hω _ (hm z)).continuousAt.comp ((b₀).continuousAt (mem_univ z)))
    (fun x y h => (b₀).injOn (mem_univ x) (mem_univ y) (hι (hm x) (hm y) h)) ?_
  apply IsOpenMap.of_nhds_le
  intro x
  rw [← map_map,(b₀).map_nhds_eq (mem_univ x),(disk_inverse φ hι hω _ (hm _)).1]
  exact le_rfl

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
