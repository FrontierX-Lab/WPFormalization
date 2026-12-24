import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskInside

/-! The local positive turn lifts as one inverse right twist in every genus. -/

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

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


variable (hpos : ∀ γ : ℂ → ℍ, γ 0 = a.axis 0 →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 → (∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) →
    positive (invFun φ ∘ (E ∘ referenceProjection R) ∘ γ))

include hr hφ hpos in
theorem lifted_turn
    (hA : ∀ u, 3 / 4 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p)
    (J : M ≃ₜ M) (hJ : ∀ i, J (E (referenceCentre P i)) = E (referenceCentre P i))
    (hJ' : ∀ z ∉ A₀, J z = z) (hspin : ∀ u, J (φ u) = φ (spin 1 u)) :
    ∃ l : ℍ ≃ₜ ℍ,
      (∀ z, p (l z) = J (p z)) ∧
      (∀ w ∈ componentStabilizer a s.left, ∀ x : ℍ, l ((w : PSL2) • x) = (w : PSL2) • l x) ∧
      ∀ w ∈ componentStabilizer a s.right, ∀ x : ℍ,
        l ((w : PSL2) • x) = ((a.deck⁻¹ * w * a.deck : Word) : PSL2) • l x := by
  have hw : p (a.axis 0) = φ (ρ (circleParam 0)) := by
    simpa using read_axis_all E φ ρ hr 0
  obtain ⟨l,hl,hL⟩ := marked_lift P E J hJ (a.axis 0) (by
    change J (p _) = p _
    rw [hw,hspin,spin_outer _ (Circle.norm_coe _).ge])
  obtain ⟨U,hi,hu,b,hb,hp⟩ := angle ρ
  obtain ⟨v,hv0,hv1,hv⟩ := reverse_path U hi hb hp
  let q : C(I, ℍ) := ⟨fun t => a.axis (v t * a.period),
    a.isometry.continuous.comp (v.continuous.mul continuous_const)⟩
  have hq0 : q 0 = a.axis 0 := by simp [q,hv0]
  have hq1 : q 1 = a.axis (-b * a.period) := by simp [q,hv1]
  have hq (t : I) :
      p (q t) = φ ((circleParam (-(t : ℝ)) : ℂ) * (ρ (circleParam 0) : ℂ)) := by
    change p (a.axis (v t * a.period)) = _
    rw [read_axis_all E φ ρ hr,← hu,← hu,hv]
    have he : (circleParam ((U 0) - t.val) : Circle) =
        (circleParam (-(t:ℝ)) : Circle) * (circleParam (U 0) : Circle) := by
      unfold circleParam
      rw [←AddCircle.toCircle_add,←AddCircle.coe_add,sub_eq_add_neg,add_comm]
    rw [he]
    rfl
  rcases direction E s φ hφ ρ hr hpos U hi hu hb hp with ⟨hb',h₁,h₂⟩ | ⟨hb',h₁,h₂⟩
  · have hd : q 1 = ((a.deck⁻¹ : Word) : PSL2) • a.axis 0 := by
      rw [hq1,hb',Subgroup.coe_inv,eq_inv_smul_iff,a.translates]
      ring_nf
    have hleft := inside_turn E φ hφ J l hL hl s.left s.leftFrontier h₁ hA hspin _ hw
      q hq0 hq a.deck⁻¹ hd
    have hright := outside_fixed E φ hφ J l hL hl s.right s.rightFrontier h₂ hJ'
    refine ⟨l.trans (deckMap a.deck⁻¹),fun z => ?_,fun w hw x => ?_,fun w hw x => ?_⟩
    · exact (congrArg E (projection_deck a.deck⁻¹ (l z))).trans (hL z)
    · change ((a.deck⁻¹ : Word) : PSL2) • l ((w : PSL2) • x) =
        (w : PSL2) • ((a.deck⁻¹ : Word) : PSL2) • l x
      rw [hleft w hw,inv_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
        mul_smul,mul_smul,inv_smul_smul]
    · change ((a.deck⁻¹ : Word) : PSL2) • l ((w : PSL2) • x) =
        ((a.deck⁻¹ * w * a.deck : Word) : PSL2) • ((a.deck⁻¹ : Word) : PSL2) • l x
      rw [hright w hw,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
        mul_smul,mul_smul,smul_inv_smul]
  · have hd : q 1 = (a.deck : PSL2) • a.axis 0 := by
      rw [hq1,hb',a.translates,zero_add,neg_neg,one_mul]
    refine ⟨l,hL,outside_fixed E φ hφ J l hL hl s.left s.leftFrontier h₁ hJ',?_⟩
    exact inside_turn E φ hφ J l hL hl s.right s.rightFrontier h₂ hA hspin _ hw
      q hq0 hq a.deck hd


end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
