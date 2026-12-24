import Papers.WP.Proof.Local.IntrinsicLift.Components
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber

/-! Equal actual downstairs interiors, together with the normal oriented
projection equations, produce an ambient deck transporter, full upstairs
interior/domain matching and the actual native subgroup conjugacy. Equal
images alone are not used as an isometry premise. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

/-- A contained nonempty actual lifted component has its native stabilizer
contained in the second native stabilizer. -/
theorem native_maps_le_of_liftedInterior_subset (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q₁ Q₂ : IntrinsicPiece B) (a₁ a₂ : PSL2)
    (hi₁ : (interior Q₁.model.surface.domain).Nonempty)
    (hp₁ : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (a₁ • z))
    (hp₂ : ∀z∈Q₂.model.surface.domain,
      Q₂.point (Q₂.model.surface.project z)=B.surface.project (a₂ • z))
    (hU : liftedInterior B Q₁ a₁⊆liftedInterior B Q₂ a₂) :
    (sourceDeck Q₁.model.surface).map (MulAut.conj a₁).toMonoidHom ≤
      (sourceDeck Q₂.model.surface).map (MulAut.conj a₂).toMonoidHom := by
  intro g hg
  obtain ⟨z,hz⟩:=hi₁
  have hx₁ : a₁ • z∈liftedInterior B Q₁ a₁ := ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hew⟩:=hU hx₁
  have hgx := hU (native_preserves_liftedInterior B Q₁ a₁ g hg ⟨a₁ • z,hx₁,rfl⟩)
  obtain ⟨w',hw',hew'⟩:=hgx
  apply intrinsic_overlap_mem B hc Q₂ a₂ ⟨w,hw⟩ hp₂ g
    (intrinsic_deck_map_le B hc Q₁ a₁ ⟨z,hz⟩ hp₁ hg) w w' hw hw'
  exact (congrArg (fun x:ℍ=>g • x) hew).trans hew'.symm

/-- A normal lift with the SAME actual image has an actual ambient deck
transporter to the second lift, not a freely supplied completion map. -/
theorem exists_sameImage_lift_transporter (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q₁ Q₂ : IntrinsicPiece B) (a₁ a₂ : PSL2)
    (hi₁ : (interior Q₁.model.surface.domain).Nonempty)
    (hp₁ : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (a₁ • z))
    (hp₂ : ∀z∈Q₂.model.surface.domain,
      Q₂.point (Q₂.model.surface.project z)=B.surface.project (a₂ • z))
    (hY : Q₁.point '' intrinsicInterior Q₁.model=Q₂.point '' intrinsicInterior Q₂.model) :
    ∃ d : sourceDeck B.surface,
      liftedInterior B Q₁ ((d:PSL2)*a₁)=liftedInterior B Q₂ a₂ := by
  obtain ⟨z₁,hz₁⟩:=hi₁
  have hym : Q₁.point (Q₁.model.surface.project z₁)∈
      Q₂.point '' intrinsicInterior Q₂.model := hY ▸
    (show Q₁.point (Q₁.model.surface.project z₁)∈Q₁.point '' intrinsicInterior Q₁.model from
      ⟨Q₁.model.surface.project z₁,⟨z₁,hz₁,rfl⟩,rfl⟩)
  obtain ⟨_,⟨z₂,hz₂,rfl⟩,he⟩:=hym
  have hax : B.surface.project (a₁ • z₁)=B.surface.project (a₂ • z₂) := by
    rw [←hp₁ _ (interior_subset hz₁),←hp₂ _ (interior_subset hz₂)]
    exact he.symm
  have hall (w:ℍ) : w∈B.surface.domain := by rw [hc]; trivial
  obtain ⟨δ,hδ⟩:=(B.surface.fibers (a₁ • z₁) (hall _) (a₂ • z₂) (hall _)).mp hax
  let d : sourceDeck B.surface := (sourceDeckEquiv B.surface).symm δ
  have hd : (d:PSL2) • (a₁ • z₁)=a₂ • z₂ := by
    have haction:=sourceDeckEquiv_action B.surface d (a₁ • z₁)
    rw [MulEquiv.apply_symm_apply] at haction
    exact haction.symm.trans hδ
  have hp₁' : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (((d:PSL2)*a₁) • z) := by
    intro z hz
    rw [mul_smul,sourceDeck_project B.surface d (hall _)]
    exact hp₁ z hz
  refine ⟨d,?_⟩
  rw [liftedInterior_eq_component B hc Q₁ _ hp₁' z₁ hz₁,
    liftedInterior_eq_component B hc Q₂ a₂ hp₂ z₂ hz₂,hY,mul_smul,hd]

/-- The same transporter simultaneously matches the complete closed lift
domains and the complete actual native subgroups. -/
theorem sameImage_domain_and_deck (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q₁ Q₂ : IntrinsicPiece B) (a₁ a₂ : PSL2)
    (hi₁ : (interior Q₁.model.surface.domain).Nonempty)
    (hp₁ : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (a₁ • z))
    (hp₂ : ∀z∈Q₂.model.surface.domain,
      Q₂.point (Q₂.model.surface.project z)=B.surface.project (a₂ • z))
    (hY : Q₁.point '' intrinsicInterior Q₁.model=Q₂.point '' intrinsicInterior Q₂.model) :
    ∃ d : sourceDeck B.surface,
      ((fun z:ℍ=>((d:PSL2)*a₁) • z) '' Q₁.model.surface.domain=
        (fun z:ℍ=>a₂ • z) '' Q₂.model.surface.domain) ∧
      ((sourceDeck Q₁.model.surface).map (MulAut.conj ((d:PSL2)*a₁)).toMonoidHom=
        (sourceDeck Q₂.model.surface).map (MulAut.conj a₂).toMonoidHom) := by
  obtain ⟨d,hU⟩:=exists_sameImage_lift_transporter B hc Q₁ Q₂ a₁ a₂ hi₁ hp₁ hp₂ hY
  have hall (w:ℍ) : w∈B.surface.domain := by rw [hc]; trivial
  have hp₁' : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (((d:PSL2)*a₁) • z) := by
    intro z hz
    rw [mul_smul,sourceDeck_project B.surface d (hall _)]
    exact hp₁ z hz
  obtain ⟨z₁,hz₁⟩:=hi₁
  obtain ⟨z₂,hz₂,_⟩:=hU ▸
    (show ((d:PSL2)*a₁) • z₁∈liftedInterior B Q₁ ((d:PSL2)*a₁) from ⟨z₁,hz₁,rfl⟩)
  refine ⟨d,?_,?_⟩
  · have hc₁ := WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain
      Q₁.model.surface.domain Q₁.model.surface.domain_closed Q₁.model.surface.domain_convex z₁ hz₁
    have hc₂ := WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain
      Q₂.model.surface.domain Q₂.model.surface.domain_closed Q₂.model.surface.domain_convex z₂ hz₂
    have hcl:=congrArg closure hU
    change closure ((fun z:ℍ=>((d:PSL2)*a₁) • z) '' interior Q₁.model.surface.domain)=
      closure ((fun z:ℍ=>a₂ • z) '' interior Q₂.model.surface.domain) at hcl
    let H₁ : ℍ≃ₜℍ := (IsometryEquiv.constSMul ((d:PSL2)*a₁) : ℍ≃ᵢℍ).toHomeomorph
    let H₂ : ℍ≃ₜℍ := (IsometryEquiv.constSMul a₂ : ℍ≃ᵢℍ).toHomeomorph
    calc
      _ = H₁ '' closure (interior Q₁.model.surface.domain) := by rw [hc₁]; rfl
      _ = closure (H₁ '' interior Q₁.model.surface.domain) := H₁.image_closure _
      _ = closure (H₂ '' interior Q₂.model.surface.domain) := hcl
      _ = H₂ '' closure (interior Q₂.model.surface.domain) := (H₂.image_closure _).symm
      _ = _ := by rw [hc₂]; rfl
  · exact le_antisymm
      (native_maps_le_of_liftedInterior_subset B hc Q₁ Q₂ _ a₂ ⟨z₁,hz₁⟩ hp₁' hp₂ hU.subset)
      (native_maps_le_of_liftedInterior_subset B hc Q₂ Q₁ a₂ _ ⟨z₂,hz₂⟩ hp₂ hp₁' hU.symm.subset)

end WP.V5.IntrinsicLift
