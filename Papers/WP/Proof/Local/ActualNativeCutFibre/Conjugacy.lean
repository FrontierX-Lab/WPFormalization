import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageTransporter
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

/-! The SAME actual ambient cut image supplies an actual effective PSL
conjugacy and transports the entire core domain, not just the metric image. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ActualCutFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion

variable (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)

lemma cutSurface_mem (F : Finset (Classes.Primitive l.group)) (z : ℍ) (x : PSL2) :
    x ∈ (cutSurface Gamma l F z).val.group ↔
      ∃ a : l.group, a ∈ pieceStabilizer l.group F z ∧ (l.equivalence a : PSL2)=x := by
  constructor
  · intro hx
    obtain ⟨b,hb,hbx⟩ := Subgroup.mem_map.mp hx
    obtain ⟨a,ha,hab⟩ := Subgroup.mem_map.mp hb
    exact ⟨a,ha,(congrArg Subtype.val hab).trans hbx⟩
  · rintro ⟨a,ha,rfl⟩
    exact Subgroup.mem_map.mpr ⟨l.equivalence a,Subgroup.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩

variable (F₁ F₂ : Finset (Classes.Primitive l.group)) (z₁ z₂ : ℍ)
  (γ : l.group)
  (hU : (fun p : ℍ => γ • p) '' cutComponent l.group F₁ z₁=cutComponent l.group F₂ z₂)

include hU in
/-- Literal effective PSL conjugation induced by the actual chamber
transporter, with all original real matrices inherited from one lift. -/
theorem actual_group_conjugacy :
    (cutSurface Gamma l F₁ z₁).val.group.map
      (MulAut.conj (l.equivalence γ : PSL2)).toMonoidHom=
        (cutSurface Gamma l F₂ z₂).val.group := by
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq,rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := (cutSurface_mem Gamma l F₁ z₁ q).mp hq
    apply (cutSurface_mem Gamma l F₂ z₂ _).mpr
    refine ⟨γ*a*γ⁻¹,(stabilizer_conjugate l.group F₁ F₂ z₁ z₂ γ hU a).mpr ha,?_⟩
    simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv]
    rfl
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (cutSurface_mem Gamma l F₂ z₂ x).mp hx
    let b := γ⁻¹*a*γ
    have hb : b ∈ pieceStabilizer l.group F₁ z₁ := by
      have he : γ*b*γ⁻¹=a := by dsimp only [b];group
      exact (stabilizer_conjugate l.group F₁ F₂ z₁ z₂ γ hU b).mp (he ▸ ha)
    apply Subgroup.mem_map.mpr
    refine ⟨(l.equivalence b : PSL2),(cutSurface_mem Gamma l F₁ z₁ _).mpr ⟨b,hb,rfl⟩,?_⟩
    change (l.equivalence γ : PSL2)*(l.equivalence b : PSL2)*(l.equivalence γ : PSL2)⁻¹=(l.equivalence a : PSL2)
    dsimp only [b]
    simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv]
    group

include hU in
/-- Full actual closed domains transform with the SAME effective element. -/
theorem actual_domain_conjugacy :
    (fun p : ℍ => (l.equivalence γ : PSL2) • p) '' pieceDomain l.group F₁ z₁=
      pieceDomain l.group F₂ z₂ := by
  simpa only [lift_action, Subgroup.smul_def] using translated_domain l.group F₁ F₂ z₁ z₂ γ hU

include γ hU in
/-- If one actual factory is the native core, the other true finite-cut
factory with the same open image is also that core. This is a conclusion,
not a new completion or fibre-equality field. -/
theorem actual_core_transport
    (hCore₂ : pieceDomain l.group F₂ z₂=
      CoreCover.coreDomain (cutSurface Gamma l F₂ z₂).val.group) :
    pieceDomain l.group F₁ z₁=CoreCover.coreDomain (cutSurface Gamma l F₁ z₁).val.group := by
  have he := WP.V5.Spectral.QuotientConjugacyProof.conjugate_coreDomain
    (cutSurface Gamma l F₁ z₁) (cutSurface Gamma l F₂ z₂) (l.equivalence γ : PSL2)
    (actual_group_conjugacy Gamma l F₁ F₂ z₁ z₂ γ hU)
  have hi := (actual_domain_conjugacy Gamma l F₁ F₂ z₁ z₂ γ hU).trans (hCore₂.trans he)
  exact (Set.image_injective.mpr (MulAction.injective (l.equivalence γ : PSL2))) hi

end WP.V5.ActualCutFibre
