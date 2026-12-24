import Papers.WP.Proof.Local.IntrinsicLift.Conjugacy
import Papers.WP.Proof.Local.ActualCutFibres.SourceDeck
import Papers.WP.Proof.Local.JointSupport.Comparison

/-! Algebraic passage from the actual native stabilizers to the SAME normal
represented core groups. The source core-coordinate fields remain explicit;
no fibre identity or quantitative conclusion is placed in them. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WordLines WP.V5.Local.JointSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

lemma map_conj_comp (K : Subgroup PSL2) (a b : PSL2) :
    (K.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom=
      K.map (MulAut.conj (a*b)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change a*(b*x*b⁻¹)*a⁻¹=(a*b)*x*(a*b)⁻¹
  group

lemma map_conj_cancel (K L : Subgroup PSL2) (a b : PSL2)
    (he : K.map (MulAut.conj a).toMonoidHom=L.map (MulAut.conj b).toMonoidHom) :
    K.map (MulAut.conj (b⁻¹*a)).toMonoidHom=L := by
  have h:=congrArg (fun J:Subgroup PSL2=>J.map (MulAut.conj b⁻¹).toMonoidHom) he
  rw [map_conj_comp,map_conj_comp,inv_mul_cancel] at h
  have h1 : (MulAut.conj (1:PSL2)).toMonoidHom=MonoidHom.id PSL2 := by
    apply MonoidHom.ext
    intro x
    change 1*x*1⁻¹=x
    simp only [inv_one,one_mul,mul_one]
  rw [h1,Subgroup.map_id] at h
  exact h

/-- Actual represented groups of two normal intrinsic presentations of the
same physical component are conjugate. Their chosen core coordinates are
kept, and the ambient transporter is genuinely produced. -/
theorem exists_represented_group_conjugacy (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q₁ Q₂ : IntrinsicPiece B) (a₁ a₂ : PSL2)
    (hi₁ : (interior Q₁.model.surface.domain).Nonempty)
    (hp₁ : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (a₁ • z))
    (hp₂ : ∀z∈Q₂.model.surface.domain,
      Q₂.point (Q₂.model.surface.project z)=B.surface.project (a₂ • z))
    (hY : Q₁.point '' intrinsicInterior Q₁.model=Q₂.point '' intrinsicInterior Q₂.model)
    (Γ₁ Γ₂ : SurfaceGroup)
    (C₁ : CoreCoordinateRealization Q₁.model.surface Γ₁)
    (C₂ : CoreCoordinateRealization Q₂.model.surface Γ₂) :
    ∃ c : PSL2, Γ₁.val.group.map (MulAut.conj c).toMonoidHom=Γ₂.val.group := by
  obtain ⟨d,_,hG⟩:=sameImage_domain_and_deck B hc Q₁ Q₂ a₁ a₂ hi₁ hp₁ hp₂ hY
  rw [WP.V5.ActualCutFibres.sourceDeck_eq_of_core _ Γ₁ C₁,
    WP.V5.ActualCutFibres.sourceDeck_eq_of_core _ Γ₂ C₂,
    map_conj_comp,map_conj_comp] at hG
  exact ⟨_,map_conj_cancel _ _ _ _ hG⟩

/-- The true source core group of a constructed presentation can be compared
to the represented core of the selected actual cut without requiring a new
core-coordinate realization for the constructed presentation. -/
theorem exists_source_represented_group_conjugacy (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q₁ Q₂ : IntrinsicPiece B) (a₁ a₂ : PSL2)
    (hi₁ : (interior Q₁.model.surface.domain).Nonempty)
    (hp₁ : ∀z∈Q₁.model.surface.domain,
      Q₁.point (Q₁.model.surface.project z)=B.surface.project (a₁ • z))
    (hp₂ : ∀z∈Q₂.model.surface.domain,
      Q₂.point (Q₂.model.surface.project z)=B.surface.project (a₂ • z))
    (hY : Q₁.point '' intrinsicInterior Q₁.model=Q₂.point '' intrinsicInterior Q₂.model)
    (h₁ : DeckRegularity Q₁.model.surface)
    (hCore₁ : Q₁.model.surface.domain=CoreCover.coreDomain (sourceDeck Q₁.model.surface))
    (Γ₂ : SurfaceGroup) (C₂ : CoreCoordinateRealization Q₂.model.surface Γ₂) :
    ∃ c : PSL2,
      (sourceCoreGroup Q₁.model.surface h₁ hCore₁ hi₁).val.val.group.map
        (MulAut.conj c).toMonoidHom=Γ₂.val.group := by
  obtain ⟨d,_,hG⟩:=sameImage_domain_and_deck B hc Q₁ Q₂ a₁ a₂ hi₁ hp₁ hp₂ hY
  rw [WP.V5.ActualCutFibres.sourceDeck_eq_of_core _ Γ₂ C₂,map_conj_comp] at hG
  exact ⟨_,map_conj_cancel _ _ _ _ hG⟩

end WP.V5.IntrinsicLift
