import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPatch

/-! The disk lift is conformal off the compact motion region. -/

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

def Lifted (T : M ≃ₜ M) (L : ℂ → ℂ) (q : ℂ → M) : Prop :=
  (∃ ψ' : ℂ → M, OrdinaryDisk ψ' ∧ ∀ z ∈ D₀, ψ' (L z) = T (q z)) ∧
    L 0 = 0 ∧ ∃ u : ↥D₀ ≃ₜ ↥D₀, ∀ z : ↥D₀, L z = (u z).val

local notation "S₀" => D₀ ∩ ψ ⁻¹' (φ '' K)
include hψ hk in
theorem off_open : IsOpen (D₀ \ S₀) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hm : ψ z ∉ φ '' K := fun h => hz.2 ⟨hz.1,h⟩
  filter_upwards [isOpen_ball.eventually_mem hz.1,
    (hψ _ hz.1).1.continuousAt.eventually (hk.isOpen_compl.eventually_mem hm)] with w hw hw'
  exact ⟨hw,fun h => hw' h.2⟩

include hψ hk in
theorem off_regular {T : M ≃ₜ M} {L : ℂ → ℂ} (h : Lifted T L ψ) (ht : EqOn T id (φ '' K)ᶜ)
    {z : ℂ} (hz : z ∈ D₀ \ S₀) : AnalyticAt ℂ L z := by
  obtain ⟨⟨ψ',hp,he⟩,_,u,hu⟩ := h
  obtain ⟨hm,hl,_⟩ := homeo_at hu
  have hv : ψ' ∘ L =ᶠ[𝓝 z] ψ ∘ id := by
    filter_upwards [(off_open φ hψ hk).eventually_mem hz] with v hv
    exact (he _ hv.1).trans (ht (fun a => hv.2 ⟨hv.1,a⟩))
  obtain ⟨B,hB,hB'⟩ := cover_post hp (F := id) (hψ _ hz.1).1
    (hl.continuousAt (isOpen_ball.mem_nhds hz.1)) (hm hz.1) hv
  exact hB.congr hB'.symm

include hi ho hψ hc in
theorem on_regular {T : M ≃ₜ M} {L : ℂ → ℂ} {t : ℂ} (h : Lifted T L ψ)
    (hT : ∀ z ∈ D₀, T (φ z) = φ (z + t * f z) ∧ z + t * f z ∈ D₀)
    {z : ℂ} (hz : z ∈ D₁) :
    ContDiffAt ℝ 1 L z ∧ ∀ c : ℂ, dbar (shift (g₀) f t) z = c * dz (shift (g₀) f t) z →
      dbar L z = c * dz L z := by
  obtain ⟨⟨_,hp,he⟩,_,u,hu⟩ := h
  obtain ⟨hm,hl,_⟩ := homeo_at hu
  obtain ⟨B,hB,hB'⟩ := region_germ φ hi ho hψ hp hT he hz
    (hl.continuousAt (isOpen_ball.mem_nhds hz.1)) (hm hz.1)
  have hg := (region_regular φ hi ho hψ z hz).1
  refine ⟨(post_regular hg hc hB hB').1,fun c => postcompose ?_ hB.differentiableAt hB'⟩
  have he := hg.differentiableAt.restrictScalars ℝ
  exact he.add (((hc.differentiable one_ne_zero ((g₀) z)).comp z he).const_mul t)

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
