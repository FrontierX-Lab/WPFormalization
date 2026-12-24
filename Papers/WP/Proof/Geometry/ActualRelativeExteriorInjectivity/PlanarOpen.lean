import Papers.WP.Proof.Topology.Classical.PlanarInvarianceOfDomain
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.CollarInjectivity
open Set _root_.Topology WP.Topology.Classical.PlanarInvarianceOfDomain

/-- OWN open-map adapter: apply the exact ordinary input to EACH actual
open subdomain. No inverse continuity, nonempty or connectedness is assumed. -/
theorem planar_isOpenMap (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (f : U → ℝ × ℝ) (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpenMap f := by
  intro A hA
  let V := (Subtype.val : U → ℝ × ℝ) '' A
  have hV : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap A hA
  let e : A ≃ₜ V := Topology.IsEmbedding.subtypeVal.homeomorphImage A
  let g : V → ℝ × ℝ := fun z => f (e.symm z).val
  have hg : Continuous g := hf.comp (continuous_subtype_val.comp e.symm.continuous)
  have hgi : Function.Injective g :=
    hinj.comp (Subtype.val_injective.comp e.symm.injective)
  have ho := planar_invariance_of_domain V hV g hg hgi
  have he : range g = f '' A := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(e.symm z).val, (e.symm z).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e ⟨x, hx⟩, by simp only [g, e.symm_apply_apply]⟩
  exact he ▸ ho

/-- OWN chart-domain adapter. The target is a genuine homeomorphic
subspace of the plane; its open-map property is deduced, not a premise. -/
theorem homeomorphic_planar_isOpenMap
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {U V : Set (ℝ × ℝ)} (eX : X ≃ₜ U) (eY : Y ≃ₜ V) (hU : IsOpen U)
    (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpenMap f := by
  let g : U → ℝ × ℝ := fun z => (eY (f (eX.symm z))).val
  have hg : Continuous g := continuous_subtype_val.comp
    (eY.continuous.comp (hf.comp eX.symm.continuous))
  have hgi : Function.Injective g :=
    Subtype.val_injective.comp (eY.injective.comp (hinj.comp eX.symm.injective))
  have ho := planar_isOpenMap U hU g hg hgi
  have hsub : IsOpenMap (fun z : U => eY (f (eX.symm z))) :=
    ho.subtype_mk (fun z => (eY (f (eX.symm z))).property)
  have h := eY.symm.isOpenMap.comp (hsub.comp eX.isOpenMap)
  have he : eY.symm ∘ (fun z : U => eY (f (eX.symm z))) ∘ eX = f := by
    funext x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  exact he ▸ h

end WP.V5.Stage1.CollarInjectivity
