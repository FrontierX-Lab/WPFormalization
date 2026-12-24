import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskPositive

/-! The exact lifted positive meridian of a separating pair in arbitrary genus. -/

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

variable (hpos : ∀ γ : ℂ → ℍ, γ 0 = a.axis 0 →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 → (∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) →
    positive (invFun φ ∘ (E ∘ referenceProjection R) ∘ γ))


open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
variable (haxis : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) ∈ range φ)

variable (hnc : ∀ c ∈ ({s.left, s.right} : Set (CutComponent a)),
    ∃ w ∈ componentStabilizer a c, ¬ Commute a.deck w)


include P haxis hφ hnc hpos in
theorem marked_pair {x y : ℂ} (hx : φ x ∉ range p) (hy : φ y ∉ range p)
    (hxy : x ≠ y) (hpair : ∀ z, φ z ∉ range p → z = x ∨ z = y) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ) (l : ℍ ≃ₜ ℍ),
      IsCompact K ∧ EqOn H id Kᶜ ∧
      (∀ᶠ z in 𝓝 x, H z = z-x) ∧ (∀ᶠ z in 𝓝 y, H z = 1/2 + (z-y)) ∧
      (∀ z, p (l z) = diskSpin (φ ∘ H.symm) 1 (p z)) ∧
      (∀ w ∈ componentStabilizer a s.left, ∀ z : ℍ, l ((w : PSL2) • z) = (w : PSL2) • l z) ∧
      ∀ w ∈ componentStabilizer a s.right, ∀ z : ℍ,
        l ((w : PSL2) • z) = ((a.deck⁻¹ * w * a.deck : Word) : PSL2) • l z := by
  obtain ⟨A,hA⟩ := jordan E s φ hφ haxis
  have h₁ := inside_of_pair E s φ hφ hA hnc hx hy hxy hpair
  have h₂ := inside_of_pair E s φ hφ hA hnc hy hx hxy.symm (fun z hz => (hpair z hz).symm)
  have hb : ‖(1/2 : ℂ)‖ = 1/2 := by simp
  obtain ⟨H,K,ρ,hK,hH,hr,hx',hy'⟩ := frame E φ hA hx hy hxy
    (u := 0) (v := 1/2) (by norm_num) (by rw [hb]; norm_num)
      (by norm_num) (by simpa using h₁) (by rw [hb]; norm_num [h₂])
  let θ := φ ∘ H.symm
  have ht : _root_.Topology.IsOpenEmbedding θ := hφ.comp H.symm.isOpenEmbedding
  have hθ (u) (hu : 3 / 4 < ‖u‖) (_ : ‖u‖ ≤ 1) : θ u ∈ range p := by
    by_contra h
    rcases hpair _ h with he|he
    · have hv := hx'.self_of_nhds
      rw [sub_self,add_zero] at hv
      have hu₀ : u = 0 := (H.apply_symm_apply _).symm.trans ((congrArg H he).trans hv)
      norm_num [hu₀] at hu
    have hv := hy'.self_of_nhds
    rw [sub_self,add_zero] at hv
    have hu₀ : u = (1/2 : ℂ) := (H.apply_symm_apply _).symm.trans ((congrArg H he).trans hv)
    rw [hu₀,hb] at hu
    norm_num at hu
  have hv : p (a.axis 0) ∈ range φ := by simpa using haxis 0
  obtain ⟨l,h⟩ := closed_turn P E s θ ht ρ hr
    (frame_positive E φ hφ hpos hv H hK hH) hθ
  exact ⟨H,K,l,hK,hH,by simpa only [zero_add] using hx',hy',h⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
