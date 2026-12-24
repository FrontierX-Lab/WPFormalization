import Papers.WP.Proof.Local.IntrinsicLift.Inclusion

/-! Genuine lift-overlap rigidity for the existing actual intrinsic piece.
The embedding on the intrinsic interior and both original covering fibre laws
produce the stabilizer; no prescribed subgroup equality is supplied. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

theorem sourceDeck_eq_of_smul_eq (S : QuotientSurface.{u})
    (g h : sourceDeck S) (z : ℍ) (he : (g:PSL2) • z=(h:PSL2) • z) : g=h := by
  have hx : h⁻¹*g=1 := sourceDeck_free S (h⁻¹*g) z (by
    change ((h:PSL2)⁻¹*(g:PSL2)) • z=z
    rw [mul_smul,he,inv_smul_smul])
  exact (inv_mul_eq_one.mp hx).symm

/-- If two ambient translates of the native lifted interior meet, the
translating element belongs to the native subgroup transported by the normal
oriented coordinate. The quotient embedding is used only on the interior. -/
theorem intrinsic_overlap_mem (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q : IntrinsicPiece B) (a : PSL2)
    (hi : (interior Q.model.surface.domain).Nonempty)
    (hp : ∀z∈Q.model.surface.domain,
      Q.point (Q.model.surface.project z)=B.surface.project (a • z))
    (g : PSL2) (hg : g∈sourceDeck B.surface)
    (z w : ℍ) (hz : z∈interior Q.model.surface.domain)
    (hw : w∈interior Q.model.surface.domain) (he : g • (a • z)=a • w) :
    g∈(sourceDeck Q.model.surface).map (MulAut.conj a).toMonoidHom := by
  have hzD := interior_subset hz
  have hwD := interior_subset hw
  have hpz : a • z∈B.surface.domain := by rw [hc]; trivial
  have hpr : Q.model.surface.project z=Q.model.surface.project w := by
    apply Q.interior_injective ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    rw [hp _ hzD,hp _ hwD]
    exact (sourceDeck_project B.surface ⟨g,hg⟩ hpz).symm.trans
      (congrArg B.surface.project he)
  obtain ⟨δ,hδ⟩:=(Q.model.surface.fibers z hzD w hwD).mp hpr
  let d : sourceDeck Q.model.surface := (sourceDeckEquiv Q.model.surface).symm δ
  have hd : (d:PSL2) • z=w := by
    have haction:=sourceDeckEquiv_action Q.model.surface d z
    rw [MulEquiv.apply_symm_apply] at haction
    exact haction.symm.trans hδ
  let b : PSL2 := a*(d:PSL2)*a⁻¹
  have hb : b∈(sourceDeck Q.model.surface).map (MulAut.conj a).toMonoidHom :=
    ⟨(d:PSL2),d.property,rfl⟩
  have hbA := intrinsic_deck_map_le B hc Q a hi hp hb
  have hact : b • (a • z)=a • w := by
    change (a*(d:PSL2)*a⁻¹) • (a • z)=a • w
    rw [mul_smul,mul_smul,inv_smul_smul,hd]
  have hdg := sourceDeck_eq_of_smul_eq B.surface ⟨g,hg⟩ ⟨b,hbA⟩ (a • z)
    (he.trans hact.symm)
  have hgb : g=b := congrArg Subtype.val hdg
  exact hgb ▸ hb

end WP.V5.IntrinsicLift
