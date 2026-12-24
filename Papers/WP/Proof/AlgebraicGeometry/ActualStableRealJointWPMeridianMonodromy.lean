import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSideAction

/-! The positively moving pair induces the inverse physical full twist on the actual right shore. -/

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

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

variable (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ)

variable {a : PSLAxis R.val} (s : CutSides a) (ρ : Circle ≃ₜ Circle)
local notation "f" => planeRead P e H

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

variable (φ : ℂ → M) (hφ : Continuous φ)
    (he : ∀ z, E (referenceProjection R z) = φ (planeRead P e H z))
    (j : ℍ ≃ₜ ℍ)
    (hj : ∀ z, E (referenceProjection R (j z)) = φ (spin 1 (planeRead P e H z)))
    (hj0 : j (a.axis 0) = a.axis 0)
variable (hr : ∀ u : unitInterval, planeRead P e H (a.axis (u.val * a.period)) =
    (ρ (circleParam u.val) : ℂ))
def deckMap (d : Word) : ℍ ≃ₜ ℍ where
  toFun z := (d : PSL2) • z
  invFun z := (d : PSL2)⁻¹ • z
  left_inv := inv_smul_smul _
  right_inv := smul_inv_smul _
  continuous_toFun := (isometry_smul ℍ (d : PSL2)).continuous
  continuous_invFun := (isometry_smul ℍ (d : PSL2)⁻¹).continuous

include hr he hφ in
theorem lifted_turn {K : Set ℂ} (hk : IsCompact K) (hh : EqOn H id Kᶜ)
    (hA : ∀ u, 3 / 4 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p)
    (J : M ≃ₜ M) (hJ : ∀ i, J (E (referenceCentre P i)) = E (referenceCentre P i))
    (hspin : ∀ u, J (φ u) = φ (spin 1 u)) :
    ∃ l : ℍ ≃ₜ ℍ,
      (∀ z, p (l z) = J (p z)) ∧
      (∀ w ∈ componentStabilizer a s.left, ∀ x : ℍ, l ((w : PSL2) • x) = (w : PSL2) • l x) ∧
      ∀ w ∈ componentStabilizer a s.right, ∀ x : ℍ,
        l ((w : PSL2) • x) = ((a.deck⁻¹ * w * a.deck : Word) : PSL2) • l x := by
  have hB : ‖f (a.axis 0)‖ = 1 := by
    have hx := read_axis P e H ρ hr 0
    rw [zero_mul] at hx
    rw [hx,Circle.norm_coe]
  obtain ⟨l,hl,hL⟩ := marked_lift P E J hJ (a.axis 0) (by
    rw [he,hspin,spin_outer 1 hB.ge])
  have hj' (z : ℍ) : E (referenceProjection R (l z)) = φ (spin 1 (f z)) := by
    rw [hL,he,hspin]
  obtain ⟨U,hi,hu,b,hb,hp⟩ := angle ρ
  obtain ⟨q,hq0,hq1,hq⟩ := clockwise P e H ρ hr U hi hu hb hp
  rcases direction P e H s ρ hr hk hh U hi hu hb hp with ⟨hb',h₁,h₂⟩ | ⟨hb',h₁,h₂⟩
  · have hd : q 1 = ((a.deck⁻¹ : Word) : PSL2) • a.axis 0 := by
      rw [hq1,hb',Subgroup.coe_inv,eq_inv_smul_iff,a.translates]
      ring_nf
    have hleft := inner_action P e H E φ hφ he l hj' hl s.left s.leftFrontier h₁ hA hB
      q hq0 hq a.deck⁻¹ hd
    have hright := outer_action P e H E φ he l hj' hl s.right s.rightFrontier h₂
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
    refine ⟨l,hL,outer_action P e H E φ he l hj' hl s.left s.leftFrontier h₁,?_⟩
    exact inner_action P e H E φ hφ he l hj' hl s.right s.rightFrontier h₂ hA hB q hq0 hq a.deck hd

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
