import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskStabilizers

/-! A meridian for a single genuine geodesic in a conformal two-centre disk. -/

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

local notation "ψ" => φ ∘ b₀
variable (ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (E ∘ referenceProjection R))
    (haxis : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) ∈ φ '' ball (0 : ℂ) 1)
    (hnc : ∀ c ∈ ({s.left,s.right} : Set (CutComponent a)),
      ∃ w ∈ componentStabilizer a c, ¬ Commute a.deck w)

variable {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (hy' : y ≠ 0)
    (h₀ : φ 0 ∉ range (E ∘ referenceProjection R)) (h₁ : φ y ∉ range (E ∘ referenceProjection R))
    (hpair : ∀ z ∈ ball (0 : ℂ) 1, φ z ∉ range (E ∘ referenceProjection R) → z = 0 ∨ z = y)

include hι hω ha haxis hnc hy hy' h₀ h₁ hpair in
theorem analytic_meridian :
    ∃ (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (J : ℝ → M ≃ₜ M)
      (l : ℍ ≃ₜ ℍ),
      w (circleParam 0) = y ∧ (∀ z, w z ∈ D₀) ∧ turn w hc hn = 1 ∧
      Continuous (fun u : ℝ × M => J u.1 u.2) ∧ (∀ x, J 0 x = x) ∧
      (∀ t, J t (φ y) = φ (w (circleParam t))) ∧
      (∀ i, E (referenceCentre P i) ≠ φ y → ∀ t,
        J t (E (referenceCentre P i)) = E (referenceCentre P i)) ∧
      (∀ i, ⇑(J 1) =ᶠ[𝓝 (E (referenceCentre P i))] id) ∧
      (∀ z, p (l z) = J 1 (p z)) ∧
      (∀ b ∈ componentStabilizer a s.left, ∀ z : ℍ, l ((b : PSL2) • z) = (b : PSL2) • l z) ∧
      ∀ b ∈ componentStabilizer a s.right, ∀ z : ℍ,
        l ((b : PSL2) • z) = ((a.deck⁻¹ * b * a.deck : Word) : PSL2) • l z := by
  have hpos (γ : ℂ → ℍ) (h : γ 0 = a.axis 0)
      (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0) (hi : ∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) :
      positive (invFun (ψ) ∘ p ∘ γ) := by
    obtain ⟨δ,hδ,hi⟩ := hi
    apply disk_positive E φ hι hω (Homeomorph.refl ℍ) isotopicToIdentity_refl
      ha γ hγ hδ hi
    rw [h]
    simpa using haxis 0
  have hax (u : I) : p (a.axis (u.val * a.period)) ∈ range (ψ) := by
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
  obtain ⟨H,K,l,hK,hH,hx,hY,hl⟩ := marked_pair P E s (ψ) (open_plane φ hι hω)
    hpos hax hnc h₀' (h₁'.symm ▸ h₁) hn ht
  have hx : H 0 = 0 := by simpa using hx.self_of_nhds
  have hY : H ((b₀).symm y) = 1/2 := by simpa using hY.self_of_nhds
  let θ := ψ ∘ H.symm
  have ht : _root_.Topology.IsOpenEmbedding θ := (open_plane φ hι hω).comp H.symm.isOpenEmbedding
  have hθ (z) (h : θ z ∉ range p) : z = 0 ∨ z = 1 / 2 := by
    have hv := hpair _ ((b₀).map_source (mem_univ (H.symm z))) h
    have he : (b₀).symm ((b₀) (H.symm z)) = H.symm z := (b₀).left_inv (mem_univ _)
    rcases hv with h|h
    · rw [h,univUnitBall_symm_apply_zero] at he
      exact Or.inl ((H.apply_symm_apply _).symm.trans ((congrArg H he.symm).trans hx))
    rw [h] at he
    exact Or.inr ((H.apply_symm_apply _).symm.trans ((congrArg H he.symm).trans hY))
  have he : θ (1/2) = φ y := by
    dsimp only [θ,Function.comp_apply]
    rw [← hY,H.symm_apply_apply,(b₀).right_inv hy]
  obtain ⟨hc,hn,hd⟩ := moving_turn H hK hH hx
  refine ⟨moving H,hc,hn,turnMap θ ht,l,moving_closed H hy hY,
    fun _ => (b₀).map_source (mem_univ _),hd,diskSpin_continuous θ ht,
    diskSpin_start θ ht,?_,?_,fun i => (mark_support P E θ ht hθ i).2,hl⟩
  · intro t
    rw [← he]
    exact diskSpin_label θ ht t
  intro i hi t
  rw [← he] at hi
  exact ((mark_support P E θ ht hθ i).1 t).resolve_right hi

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
