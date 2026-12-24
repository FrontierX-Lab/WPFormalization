import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction
import Papers.WP.Proof.Local.DisjointCarriers.SewnCoreCoordinates

/-! Transport of the physical core coordinates and boundary labels across
representatives of one point of labelled bordered moduli. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedWP

universe u w

private theorem boundary_deck_conjugate {S : QuotientSurface.{u}} {p q : PSL2}
    {b : DeckIsometry} (hb : SameBoundaryDeckClass S b p)
    (hq : pslToIsometryHom q ∈ S.Γ) : SameBoundaryDeckClass S b (q * p * q⁻¹) := by
  obtain ⟨d, hd⟩ := hb
  refine ⟨d * (⟨pslToIsometryHom q, hq⟩ : S.Γ)⁻¹, ?_⟩
  rcases hd with hd | hd
  · left
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hd]
    group
  · right
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hd]
    group

variable {R : CofiniteSurfaceGroup} {h a k : ℕ} {P : PeripheralSystem R.val (a + k)}
  {x : Fin k → ℝ}

/-- The coordinates and all primitive boundary classes refer to one and the same model. -/
def RealizesMarkedBoundaries (N : HuangBorderedSurface.{u, w} h a k x)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths a x)) : Prop :=
  ∃ C : CoreCoordinateRealization N.model.surface (markedImage ρ),
    ∀ i : Fin k, SameBoundaryDeckClass N.model.surface
      ((N.model.curves.representative (N.boundary.curve (N.boundaryIndex i))).deck : DeckIsometry)
      (C.coordinate * ρ.val.hom (P.generator (Fin.natAdd a i)) * C.coordinate⁻¹)

/-- Keep the physical bordered surface fixed and change its normalized coordinate
using the actual labelled marking orbit. -/
theorem RealizesMarkedBoundaries.change {N : HuangBorderedSurface.{u, w} h a k x}
    {ρ σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths a x)}
    (hρ : RealizesMarkedBoundaries N ρ) (he : toModuli ρ = toModuli σ)
    (hσ : QuotientGeometrySpecification (markedImage σ)) : RealizesMarkedBoundaries N σ := by
  obtain ⟨C, hC⟩ := hρ
  obtain ⟨α, hα, c, hc⟩ :=
    (bordered_toModuli_eq_iff_markingOrbit P _ ρ σ).mp he
  have hc' : (markedImage σ).val.group.map (MulAut.conj c).toMonoidHom =
      (markedImage ρ).val.group := by
    change σ.val.hom.range.map (MulAut.conj c).toMonoidHom = ρ.val.hom.range
    ext d
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨α z, by simp [hc]; group⟩
    · rintro ⟨z, rfl⟩
      exact ⟨σ.val.hom (α.symm z), ⟨_, rfl⟩, by simp [hc]; group⟩
  refine ⟨C.preconjugate hσ c hc', ?_⟩
  intro i
  obtain ⟨b, hb⟩ := hα.1 (Fin.natAdd a i)
  let q := C.coordinate * ρ.val.hom b * C.coordinate⁻¹
  have hq : pslToIsometryHom q ∈ N.model.surface.Γ := by
    rw [C.group_eq]
    exact ⟨q, ⟨ρ.val.hom b, ⟨b, rfl⟩, rfl⟩, rfl⟩
  have eq : (C.preconjugate hσ c hc').coordinate *
      σ.val.hom (P.generator (Fin.natAdd a i)) * (C.preconjugate hσ c hc').coordinate⁻¹ =
      q * (C.coordinate * ρ.val.hom (P.generator (Fin.natAdd a i)) * C.coordinate⁻¹) * q⁻¹ := by
    simp only [CoreCoordinateRealization.preconjugate, hc, hb, map_mul, map_inv, q]
    group
  rw [eq]
  exact boundary_deck_conjugate (hC i) hq

end WP.V5.Local.BorderedSource
