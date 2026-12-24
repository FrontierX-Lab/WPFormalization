import Papers.WP.Proof.Geometry.ActualPulledSectionComposition
import Papers.WP.Proof.Geometry.OriginalMarkedIdealFrameCoherence

/-! Framed section ratios use the actual pullback of a coefficient
on the original open. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

variable {X Y : Scheme.{0}} {M : Y.Modules}

private theorem unitFrameToScheme_section (U : Y.Opens)
    (e : M.over U ≅ (unit Y).over U) (s : unit Y ⟶ M) :
    let h : U.ι ⁻¹ᵁ ⊤ ≤ U.ι ⁻¹ᵁ U := fun x _ => x.property
    (unitFrameToScheme Y M U e).hom.app (U.ι ⁻¹ᵁ ⊤)
      (M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op (s.app ⊤ (1 : Γ(Y, ⊤)))) =
    U.ι.appLE U (U.ι ⁻¹ᵁ ⊤) h
      (overMapValue Y M (unit Y) U e.hom le_rfl (s.app U (1 : Γ(Y, U)))) := by
  intro h
  let V := U.ι ⁻¹ᵁ (⊤ : Y.Opens)
  let W := U.ι ''ᵁ V
  let hW : W ≤ U := U.ι_image_le V
  have hs := PresheafOfModules.naturality_apply s.val
    (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤))
  change s.app U ((Y.presheaf.map (homOfLE le_top).op) 1) =
    M.presheaf.map (homOfLE le_top).op (s.app ⊤ (1 : Γ(Y, ⊤))) at hs
  rw [map_one] at hs
  have ht : M.presheaf.map (homOfLE (U.ι.image_preimage_le ⊤)).op
      (s.app ⊤ (1 : Γ(Y, ⊤))) = M.presheaf.map (homOfLE hW).op (s.app U (1 : Γ(Y, U))) := by
    rw [hs, ← M.presheaf.map_comp_apply]
    rfl
  rw [unitFrameToScheme_app, ht]
  change overMapValue Y M (unit Y) U e.hom (hW.trans (show U ≤ U from le_rfl))
    (M.presheaf.map (homOfLE hW).op (s.app U (1 : Γ(Y, U)))) = _
  rw [overMapValue_naturality Y M (unit Y) U e.hom le_rfl hW]
  rw [Scheme.Opens.ι_appLE]
  rfl

/-- Two actual sections with a known ratio on a framed open retain
that ratio under the same original probe through the open. -/
theorem actualOverFramePulledSection_ratio (U : Y.Opens) (g : X ⟶ U.toScheme)
    (e : M.over U ≅ (unit Y).over U) (s t : unit Y ⟶ M) (a : Γ(Y, U))
    (h : overMapValue Y M (unit Y) U e.hom le_rfl (s.app U (1 : Γ(Y, U))) =
      a * (show Γ(Y, U) from
        overMapValue Y M (unit Y) U e.hom le_rfl (t.app U (1 : Γ(Y, U))))) :
    let f := g ≫ U.ι
    let hU : ⊤ ≤ f ⁻¹ᵁ U := fun x _ => (g x).property
    sectionImage f s = Scalars.multiply X (f.appLE U ⊤ hU a) ≫ sectionImage f t := by
  intro f hU
  let V := U.ι ⁻¹ᵁ (⊤ : Y.Opens)
  let hV : V ≤ U.ι ⁻¹ᵁ U := fun x _ => x.property
  let v := U.ι.appLE U V hV
  have he := actualPulledSection_openFrame_ratio U g s t (unitFrameToScheme Y M U e) (v a)
  have hc := Scheme.Hom.appLE_comp_appLE g U.ι U V ⊤ hV le_top
  have hg : g.appLE V ⊤ le_top = g.app V :=
    WP.Geometry.OriginalMarkedCartier.scheme_appLE_preimage g V
  rw [hg] at hc
  have ha := ConcreteCategory.congr_hom hc a
  change g.app V (v a) = f.appLE U ⊤ hU a at ha
  rw [← ha]
  apply he
  rw [unitFrameToScheme_section, unitFrameToScheme_section, h, map_mul]

end WP.Geometry.GlobalConormal
