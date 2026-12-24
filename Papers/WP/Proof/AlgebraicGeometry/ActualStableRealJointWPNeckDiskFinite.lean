import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskLocalDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGoldmanTwinWords

/-! The full twist for an actual pants axis in an injective holomorphic unit plot. -/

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


variable {g : ℕ} (D : ReferencePants R P g) (j : Fin (WP.dimension g n))
local notation "a₀" => D.axis j
local notation "s₀" => D.sides j
local notation "ψ" => φ ∘ b₀

variable (haxis : ∀ u : I,
    E (referenceProjection R ((D.axis j).axis (u.val * (D.axis j).period))) ∈
      φ '' ball (0 : ℂ) 1)

include hι hω ho ha haxis in
theorem finite_lift {y : ℂ} (hy : y ∈ D₀) (hy' : y ≠ 0)
    (h₀ : φ 0 ∉ range p) (h₁ : φ y ∉ range p)
    (hpair : ∀ z ∈ D₀, φ z ∉ range p → z = 0 ∨ z = y) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ) (l : ℍ ≃ₜ ℍ),
      IsCompact K ∧ EqOn H id Kᶜ ∧ H 0 = 0 ∧ H ((b₀).symm y) = 1/2 ∧
      (∀ z, p (l z) = diskSpin (ψ ∘ H.symm) 1 (p z)) ∧
      (∀ w ∈ componentStabilizer (a₀) (s₀).left, ∀ z : ℍ, l ((w : PSL2) • z) = (w : PSL2) • l z) ∧
      ∀ w ∈ componentStabilizer (a₀) (s₀).right, ∀ z : ℍ,
        l ((w : PSL2) • z) = (((a₀).deck⁻¹ * w * (a₀).deck : Word) : PSL2) • l z := by
  have hpos (γ : ℂ → ℍ) (h : γ 0 = (a₀).axis 0)
      (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0) (hi : ∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) :
      positive (invFun (ψ) ∘ p ∘ γ) := by
    obtain ⟨δ,hδ,hi⟩ := hi
    apply disk_positive E φ hι hω F ho ha γ hγ hδ hi
    rw [h]
    simpa using haxis 0
  have hnc : ∀ c ∈ ({(s₀).left,(s₀).right} : Set (CutComponent (a₀))),
      ∃ w ∈ componentStabilizer (a₀) c, ¬ Commute (a₀).deck w := by
    obtain ⟨v,w,hv,hw,hv',hw',-⟩ := WP.V5.BoundaryRelabelProposal.GoldmanTwins.words D j
    rintro c (rfl|hc)
    · exact ⟨v,hv,hv'⟩
    rw [mem_singleton_iff] at hc
    exact hc.symm ▸ ⟨w,hw,hw'⟩
  have hax (u : I) : p ((a₀).axis (u.val * (a₀).period)) ∈ range (ψ) := by
    obtain ⟨z,hz,he⟩ := haxis u
    exact ⟨_,(congrArg φ ((b₀).right_inv hz)).trans he⟩
  have h₀' : ψ 0 ∉ range p := by simpa using h₀
  have h₁' : ψ ((b₀).symm y) = φ y := congrArg φ ((b₀).right_inv hy)
  have hn : (0 : ℂ) ≠ (b₀).symm y := fun e => hy' (by
    rw [← (b₀).right_inv hy,← e,univUnitBall_apply_zero])
  have ht (z) (h : ψ z ∉ range p) : z = 0 ∨ z = (b₀).symm y := by
    rcases hpair _ ((b₀).map_source (mem_univ z)) h with he|he
    · exact Or.inl ((b₀).injOn (mem_univ z) (mem_univ 0)
        (he.trans univUnitBall_apply_zero.symm))
    exact Or.inr (((b₀).left_inv (mem_univ z)).symm.trans (congrArg (b₀).symm he))
  obtain ⟨H,K,l,hK,hH,hx,hY,hl⟩ := marked_pair P E (s₀) (ψ) (open_plane φ hι hω)
    hpos hax hnc h₀' (h₁'.symm ▸ h₁) hn ht
  exact ⟨H,K,l,hK,hH,by simpa using hx.self_of_nhds,by simpa using hY.self_of_nhds,hl⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
