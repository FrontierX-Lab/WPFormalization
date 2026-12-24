import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledModuli

/-! A labelled automorphism acts by one common conjugation on all peripheral words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology ContDiff MatrixGroups UpperHalfPlane Manifold

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

local notation "SL₂" => SL(2, ℝ)
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)

variable {g n : ℕ} (h : 2 < 2 * g + n)
    (ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
local notation "P₀" => actualWPPeripheral g n h
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀
local notation "π₀" => OrbitSurface.projection Δ₀
local notation "β" => Deck (Subtype.val (actualWPReference g n h))

theorem waist_automorphism_lift
    (e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₀)
    (he : ∀ j, e (markedCentre ρ j) = markedCentre ρ j) :
    ∃ M : SL₂, (∀ z : ℍ, oldPoint Δ₀ (π₀ (M • z)) = e (oldPoint Δ₀ (π₀ z))) ∧
      ∀ (j : Fin n) (a : β), pslConjugateOrInverse ((P₀).generator j) a →
        ∃ a' : β, pslConjugateOrInverse ((P₀).generator j) a' ∧
          ρ.val.hom a' = q₀ M * ρ.val.hom a * (q₀ M)⁻¹ := by
  have hs (j : Fin n) : e.symm (markedCentre ρ j) = markedCentre ρ j :=
    e.symm_apply_eq.mpr (he j).symm
  obtain ⟨M,D,hm,hd⟩ := filled_rigidity Δ₀ Δ₀ e (old_points ρ e he) (old_points ρ e.symm hs)
  refine ⟨M,hm,?_⟩
  intro j a ha
  obtain ⟨c,hc⟩ := unoriented_peripheral Δ₀ Δ₀ e e.continuous M D hm hd
    (word ρ j) (word ρ j) (he j)
  have ho := oriented_image ρ ρ M D hd (actualWPStableFN g n h 0 (fun _ => le_rfl))
    (actualWPPeripheral_positive g n h) j c hc
  obtain ⟨b,hb⟩ := (projected_deck ρ).mpr (show ∃ u : Δ₀, q₀ u.val = q₀ c.val from ⟨c,rfl⟩)
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := (deck_ranges ρ ρ M D hd (q₀ M * ρ.val.hom u * (q₀ M)⁻¹)).mpr
    (show _ ∈ ρ.val.hom.range from ⟨u,by group⟩)
  rcases hu with rfl|rfl
  · refine ⟨_,⟨v * b⁻¹,Or.inl rfl⟩,?_⟩
    simp only [map_mul,map_inv,hv,hb]
    conv_lhs => rw [ho]
    group
  refine ⟨_,⟨v * b⁻¹,Or.inr rfl⟩,?_⟩
  simp only [map_mul,map_inv,hv,hb]
  conv_lhs => rw [ho]
  group

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
