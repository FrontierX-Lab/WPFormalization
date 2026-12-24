import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedDownstairsChambers
import Papers.WP.Proof.Local.CutNielsen.Scope
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! Rebasing a relative chamber to an original translated lift changes
its included word by literal conjugation and keeps the marked child point. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut (axisSet_conjugate axisSet_inv)
open WP.V5.BoundaryRelabelProposal

variable (Γ : SurfaceGroup) {r : ℕ} (A : Fin r → PSLAxis Γ) (c : Vertex Γ A) (d : Deck Γ)

private theorem deck_move_conj_equivariant (e : Deck Γ) (u : Vertex Γ A) :
    componentAction Γ A d (componentAction Γ A e u) =
      componentAction Γ A (MulAut.conj d e) (componentAction Γ A d u) := by
  change d • (e • u) = MulAut.conj d e • (d • u)
  rw [MulAut.conj_apply,mul_smul,mul_smul,inv_smul_smul]

/-- The complete child of a translated lift has the literal conjugate
subgroup of the original based complete child. -/
def original_rebased_chamber_deck_equiv :
    Deck (componentSurface Γ A c) ≃* Deck (componentSurface Γ A (componentAction Γ A d c)) :=
  (subgroupDeckEquiv Γ (CutTree.componentStabilizer Γ A c)).symm.trans
    ((original_marked_componentStabilizerEquiv Γ A (MulAut.conj d)
      (componentAction Γ A d) (deck_move_conj_equivariant Γ A d) c).trans
      (subgroupDeckEquiv Γ (CutTree.componentStabilizer Γ A (componentAction Γ A d c))))

theorem original_rebased_chamber_deck_equiv_val (e : Deck (componentSurface Γ A c)) :
    (original_rebased_chamber_deck_equiv Γ A c d e : PSL2) = (d : PSL2) * (e : PSL2) * (d : PSL2)⁻¹ := by
  let I := subgroupDeckEquiv Γ (CutTree.componentStabilizer Γ A c)
  have he : ((I.symm e).val : PSL2) = (e : PSL2) := congrArg Subtype.val (I.apply_symm_apply e)
  change (MulAut.conj d (I.symm e).val : PSL2) = _
  rw [MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,he]

theorem original_rebased_chamber_deck_equiv_action (e : Deck (componentSurface Γ A c)) (z : ℍ) :
    (d : PSL2) • ((e : PSL2) • z) =
      (original_rebased_chamber_deck_equiv Γ A c d e : PSL2) • ((d : PSL2) • z) := by
  rw [original_rebased_chamber_deck_equiv_val,mul_smul,mul_smul,inv_smul_smul]

/-- Two physical geodesics lying in a single true based chamber can be
signed-conjugate in the ambient group only through that chamber's deck group. -/
theorem original_relative_interior_axes_signed_conjugate_of_ambient
    (a b : PSLAxis (componentSurface Γ A c))
    (ha : range a.axis ⊆ CutTree.componentRegion Γ A c)
    (hb : range b.axis ⊆ CutTree.componentRegion Γ A c) :
    let I := Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c))
    pslConjugateOrInverse (I a.deck) (I b.deck) → pslConjugateOrInverse a.deck b.deck := by
  intro I h
  obtain ⟨g,hg⟩ := h
  have hLine : range b.axis = (fun z : ℍ => (g : PSL2) • z) '' range a.axis := by
    rw [← axisSet_eq_range (b.deck : PSL2) b.axis b.isometry b.period b.period_pos b.translates,
      ← axisSet_eq_range (a.deck : PSL2) a.axis a.isometry a.period a.period_pos a.translates]
    rcases hg with hg | hg
    · have hd := congrArg Subtype.val hg
      change (b.deck : PSL2) = (g : PSL2) * (a.deck : PSL2) * (g : PSL2)⁻¹ at hd
      rw [hd,axisSet_conjugate]
    · have hd := congrArg Subtype.val hg
      change (b.deck : PSL2) = (g : PSL2) * (a.deck : PSL2)⁻¹ * (g : PSL2)⁻¹ at hd
      rw [hd,axisSet_conjugate,axisSet_inv]
  have hp : a.axis 0 ∈ range a.axis := mem_range_self 0
  have hq : (g : PSL2) • a.axis 0 ∈ range b.axis := hLine.symm ▸ mem_image_of_mem _ hp
  have hG := mem_componentStabilizer_of_point Γ A c g (a.axis 0) (ha hp) (hb hq)
  let d : Deck (componentSurface Γ A c) := ⟨g,Subgroup.mem_map.mpr ⟨g,hG,rfl⟩⟩
  refine ⟨d,?_⟩
  rcases hg with hg | hg
  · refine Or.inl (Subtype.ext ?_)
    exact congrArg (fun w : Deck Γ => (w : PSL2)) hg
  · refine Or.inr (Subtype.ext ?_)
    exact congrArg (fun w : Deck Γ => (w : PSL2)) hg

/-- An original ambient deck conjugation of the included subgroup
preserves the marked child holonomy class. -/
theorem original_rebased_restrict_holonomy_conjugate {R S : CofiniteSurfaceGroup}
    (J : Deck S.val →* Deck R.val) (d₀ : Deck R.val) (ρ : Representation R) :
    RepresentationConjugate (restrictMarkedHolonomy J ρ)
      (restrictMarkedHolonomy ((MulAut.conj d₀).toMonoidHom.comp J) ρ) := by
  refine ⟨(ρ.hom d₀)⁻¹,fun e => ?_⟩
  change ρ.hom (d₀ * J e * d₀⁻¹) = ((ρ.hom d₀)⁻¹)⁻¹ * ρ.hom (J e) * (ρ.hom d₀)⁻¹
  rw [map_mul,map_mul,map_inv,inv_inv]

end WP.V5.GenuineChildCut
