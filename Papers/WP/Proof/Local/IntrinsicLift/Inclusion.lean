import Papers.WP.Proof.Local.IntrinsicLift.DeckTest
import Papers.WP.Proof.External.ShortFillingGeometry

/-! Genuine deck inclusion from the normal oriented projection equation of
an intrinsic source piece. No equality to a selected factory, metric
completion or WP-integral conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

theorem sourceDeck_interior_invariant (S : QuotientSurface.{u}) (d : sourceDeck S)
    {z : ℍ} (hz : z∈interior S.domain) : (d:PSL2) • z∈interior S.domain := by
  have hs : (fun z:ℍ=>(d:PSL2) • z) '' S.domain⊆S.domain := by
    rintro _ ⟨z,hz,rfl⟩
    exact sourceDeck_invariant S d hz
  have ho := (IsometryEquiv.constSMul (d:PSL2) : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap
  exact interior_mono hs (ho.image_interior_subset S.domain ⟨z,hz,rfl⟩)

/-- The conjugate native deck group is a subgroup of the SAME complete
ambient source deck group, derived from its literal projection equation. -/
theorem native_deck_map_le (S : QuotientSurface.{u}) (A : QuotientSurface.{v})
    (hc : A.domain=univ) (F : S.Point→A.Point) (a : PSL2)
    (hi : (interior S.domain).Nonempty)
    (hp : ∀z∈S.domain,F (S.project z)=A.project (a • z)) :
    (sourceDeck S).map (MulAut.conj a).toMonoidHom ≤ sourceDeck A := by
  rintro g ⟨γ,hγ,rfl⟩
  let d : sourceDeck S := ⟨γ,hγ⟩
  let U : Set ℍ := (fun z:ℍ=>a • z) '' interior S.domain
  have hU : IsOpen U :=
    (IsometryEquiv.constSMul a : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap _ isOpen_interior
  have hn : U.Nonempty := hi.image _
  apply mem_sourceDeck_of_project_eq_on_open A hc _ U hU hn
  rintro _ ⟨z,hz,rfl⟩
  have hzD := interior_subset hz
  have hdD := sourceDeck_invariant S d hzD
  have he := congrArg F (sourceDeck_project S d hzD)
  rw [hp _ hdD,hp _ hzD] at he
  simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
    mul_smul,inv_smul_smul] using he

/-- Specialization to the existing actual intrinsic-piece record. The only
extra geometric data is its normal oriented projection identity. -/
theorem intrinsic_deck_map_le (B : BorderedGeometry.{u,w})
    (hc : B.surface.domain=univ) (Q : IntrinsicPiece B) (a : PSL2)
    (hi : (interior Q.model.surface.domain).Nonempty)
    (hp : ∀z∈Q.model.surface.domain,
      Q.point (Q.model.surface.project z)=B.surface.project (a • z)) :
    (sourceDeck Q.model.surface).map (MulAut.conj a).toMonoidHom ≤
      sourceDeck B.surface :=
  native_deck_map_le Q.model.surface B.surface hc Q.point a hi hp

end WP.V5.IntrinsicLift
