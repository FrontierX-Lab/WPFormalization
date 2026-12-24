import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralWord
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointResidue

/-! Identify the labelled cusp classes on a common uniformizing group. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof

open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀

local notation "L₀" => classicalLift (Deck G₀) (And.right (Subtype.property G₀))
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)


theorem joint_centres {G H : SurfaceGroup} (he : G = H)
    (p : Fin n → primitiveParabolics (linearGroup G))
    (q : Fin n → primitiveParabolics (linearGroup H))
    (hp : ∀ i, ∃ b : linearGroup G, q₀ (q i).val.val =
      q₀ b.val * q₀ (p i).val.val * (q₀ b.val)⁻¹) :
    ∃ e : CompleteSurface G ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface H,
      ∀ i, e (newPoint (linearGroup G) (Quotient.mk (parabolicCuspSetoid _) (p i))) =
        newPoint (linearGroup H) (Quotient.mk (parabolicCuspSetoid _) (q i)) := by
  subst H
  refine ⟨Diffeomorph.refl _ _ _,fun i => ?_⟩
  obtain ⟨b,hb⟩ := hp i
  apply congrArg (newPoint (linearGroup G))
  apply (parabolicCuspClass_eq_iff _ _ _).mpr
  refine ⟨b,Or.inl ?_⟩
  let l := classicalLift (Deck G) G.property.2
  apply l.equivalence.injective
  apply Subtype.ext
  refine (l.projects _).symm.trans (Eq.trans ?_ (l.projects _))
  change q₀ (q i).val.val = q₀ (b * (p i).val * b⁻¹ : linearGroup G).val
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_mul,map_inv]
  exact hb

open WP.V5.BoundaryRelabelProposal

theorem joint_filling {τ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P τ)
    (hP : ∀ i, IsConj (P.generator (τ i)) (r.deck (P.generator i))) :
    ∃ e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage (r.move P 0 ρ)),
      ∀ i, e (markedCentre ρ (τ i)) = markedCentre (r.move P 0 ρ) i := by
  have he : G₀ = markedImage (r.move P 0 ρ) := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg (fun S : Subgroup PSL2 => (S : Set PSL2)) (r.move_image_group P 0 ρ).symm
  refine joint_centres he (fun i => word ρ (τ i)) (word (r.move P 0 ρ)) ?_
  intro i
  obtain ⟨a,ha⟩ := isConj_iff.mp (hP i)
  obtain ⟨b,hb⟩ := (projected_deck ρ).mp (show ρ.val.hom a ∈ ρ.val.hom.range from ⟨a,rfl⟩)
  refine ⟨b,?_⟩
  rw [word_deck,word_deck,hb]
  change ρ.val.hom (r.deck (P.generator i)) = _
  rw [← ha,map_mul,map_mul,map_inv]

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
