import Papers.WP.Proof.Local.IntrinsicLift.Overlap
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex

/-! The normal intrinsic lift is proved to be a genuine whole connected
component of the SAME ambient preimage. This is stronger than image equality
and supplies the missing topological lift dictionary for comparison. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

def liftedInterior (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B) (a : PSL2) : Set ℍ :=
  (fun z:ℍ=>a • z) '' interior Q.model.surface.domain

theorem liftedInterior_open (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B) (a : PSL2) :
    IsOpen (liftedInterior B Q a) :=
  (IsometryEquiv.constSMul a : ℍ≃ᵢℍ).toHomeomorph.isOpenMap _ isOpen_interior

theorem liftedInterior_preconnected (B : BorderedGeometry.{u,v})
    (Q : IntrinsicPiece B) (a : PSL2) : IsPreconnected (liftedInterior B Q a) :=
  (WP.V5.Stage1.CoreInterior.geodesic_convex_interior_preconnected
    Q.model.surface.domain Q.model.surface.domain_convex).image _
      (isometry_smul ℍ a).continuous.continuousOn

theorem native_preserves_liftedInterior (B : BorderedGeometry.{u,v})
    (Q : IntrinsicPiece B) (a g : PSL2)
    (hg : g∈(sourceDeck Q.model.surface).map (MulAut.conj a).toMonoidHom) :
    (fun z:ℍ=>g • z) '' liftedInterior B Q a⊆liftedInterior B Q a := by
  obtain ⟨d,hd,rfl⟩:=hg
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨d • z,sourceDeck_interior_invariant Q.model.surface ⟨d,hd⟩ hz,?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,MulAut.conj_apply,
    mul_smul,inv_smul_smul]

/-- The entire lifted intrinsic interior is a component of the entire
ambient preimage of its actual image. No finite-area assumption is placed on
the complete cover of the native subgroup. -/
theorem liftedInterior_eq_component (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q : IntrinsicPiece B) (a : PSL2)
    (hp : ∀z∈Q.model.surface.domain,
      Q.point (Q.model.surface.project z)=B.surface.project (a • z))
    (z0 : ℍ) (hz0 : z0∈interior Q.model.surface.domain) :
    liftedInterior B Q a = connectedComponentIn
      (B.surface.project ⁻¹' (Q.point '' intrinsicInterior Q.model)) (a • z0) := by
  classical
  let U := liftedInterior B Q a
  let D := B.surface.project ⁻¹' (Q.point '' intrinsicInterior Q.model)
  let K := (sourceDeck Q.model.surface).map (MulAut.conj a).toMonoidHom
  let V : Set ℍ := ⋃g : sourceDeck B.surface, if (g:PSL2)∈K then ∅ else
    (fun z:ℍ=>(g:PSL2) • z) '' U
  have hU : IsOpen U := liftedInterior_open B Q a
  have hV : IsOpen V := by
    apply isOpen_iUnion
    intro g
    split_ifs
    · exact isOpen_empty
    · exact (IsometryEquiv.constSMul (g:PSL2) : ℍ≃ᵢℍ).toHomeomorph.isOpenMap _ hU
  have hUD : U⊆D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨Q.model.surface.project z,⟨z,hz,rfl⟩,hp z (interior_subset hz)⟩
  have hUV : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hVx
    obtain ⟨g,hgx⟩:=mem_iUnion.mp hVx
    split_ifs at hgx with hg
    · exact hgx
    · obtain ⟨_,⟨z,hz,rfl⟩,he⟩:=hgx
      obtain ⟨w,hw,hwx⟩:=hx
      exact hg (intrinsic_overlap_mem B hc Q a ⟨z0,hz0⟩ hp (g:PSL2) g.property
        z w hz hw (he.trans hwx.symm))
  have hcover : D⊆U∪V := by
    rintro x ⟨p,⟨z,hz,rfl⟩,he⟩
    have hax : B.surface.project (a • z)=B.surface.project x :=
      (hp z (interior_subset hz)).symm.trans he
    have hall (w:ℍ) : w∈B.surface.domain := by rw [hc]; trivial
    obtain ⟨δ,hδ⟩:=(B.surface.fibers (a • z) (hall _) x (hall _)).mp hax
    let d : sourceDeck B.surface := (sourceDeckEquiv B.surface).symm δ
    have hd : (d:PSL2) • (a • z)=x := by
      have haction:=sourceDeckEquiv_action B.surface d (a • z)
      rw [MulEquiv.apply_symm_apply] at haction
      exact haction.symm.trans hδ
    have him : x∈(fun z:ℍ=>(d:PSL2) • z) '' U := ⟨a • z,⟨z,hz,rfl⟩,hd⟩
    by_cases hk : (d:PSL2)∈K
    · exact Or.inl (native_preserves_liftedInterior B Q a (d:PSL2) hk him)
    · right
      exact mem_iUnion.mpr ⟨d,by simpa only [ite_eq_right hk] using him⟩
  have hzU : a • z0∈U := ⟨z0,hz0,rfl⟩
  apply le_antisymm
  · exact (liftedInterior_preconnected B Q a).subset_connectedComponentIn hzU hUD
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
      ((connectedComponentIn_subset D (a • z0)).trans hcover)
      ⟨a • z0,mem_connectedComponentIn (hUD hzU),hzU⟩

end WP.V5.IntrinsicLift
