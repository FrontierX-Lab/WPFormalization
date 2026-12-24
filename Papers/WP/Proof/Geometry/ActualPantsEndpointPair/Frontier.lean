import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Marked
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.BoundaryOrbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.CoreMarking WP.V5.Local.BorderedWP
open WP.V5.Stage1.CutNeighborhood WP.V5.Spectral.QuotientConjugacyProof

/-- The COMPLETE original boundary catalogue upgrades the physical axis
statement to EVERY actual frontier endpoint, without discarding full
boundary components, inverse orientations or based membership. -/
theorem uniform_actual_marked_frontier_pair (d S:ℝ) (hd:0<d) :
    ∃K:ℝ,0<K ∧ ∀(Gamma:SurfaceGroup)(Q:PeripheralSystem Gamma 2)(bd:BoundarySystem Gamma 1),
      bd.lengths 0∈Icc d S→∀(R:CofiniteSurfaceGroup)(P:PeripheralSystem R.val 3)
      (_pants:ReferencePants R P 0)(_M:CoreMarking R Gamma P Q bd),
      (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty→convexCoreArea Gamma≠⊤→
      ∀p∈frontier (CoreCover.coreDomain Gamma.val.group),
      ∃g2 g3:PSL2,Subgroup.closure ({g2,g3}:Set PSL2)=Gamma.val.group ∧
        ∀g∈({g2,g3}:Set PSL2),IsPrimitiveIn Gamma.val.group g ∧ IsAxial g ∧ dist p (g • p)≤K := by
  obtain ⟨K,hK,hPair⟩:=uniform_physical_cuff_endpoint_pair d S hd
  refine ⟨K,hK,?_⟩
  intro Gamma Q bd hL R P pants M hInt hFinite p hp
  obtain ⟨C,hC,hCuff⟩:=actual_marked_boundary_normalization Gamma Q bd R P pants M hInt hFinite
  rw [one_boundary_wall_orbit Gamma bd] at hp
  obtain ⟨δ,q,hq,hqp⟩:=mem_iUnion.mp hp
  obtain ⟨g2,g3,hgen,hAll⟩:=hPair (bd.lengths 0) hL (bd.lengths_pos 0) Gamma (bd.axis 0)
    C hC hCuff q hq
  let e:PSL2≃*PSL2:=MulAut.conj (δ:PSL2)
  have hNorm:Gamma.val.group.map e.toMonoidHom=Gamma.val.group:=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Gamma.val.group.le_normalizer δ.property)
  have hegen:Subgroup.closure ({e g2,e g3}:Set PSL2)=Gamma.val.group := by
    have him:({e g2,e g3}:Set PSL2)=e.toMonoidHom '' ({g2,g3}:Set PSL2):=by
      rw [image_pair]
      rfl
    rw [him,←MonoidHom.map_closure,hgen,hNorm]
  have hEvery (g:PSL2)(hg:g∈({g2,g3}:Set PSL2)):
      IsPrimitiveIn Gamma.val.group (e g) ∧ IsAxial (e g) ∧ dist p (e g • p)≤K := by
    obtain ⟨hPrim,hAx,hDist⟩:=hAll g hg
    have hPrim':=primitive_conjugate Gamma.val.group (δ:PSL2) g hPrim
    rw [hNorm] at hPrim'
    refine ⟨hPrim',isAxial_conjugate (δ:PSL2) g hAx,?_⟩
    rw [←hqp]
    exact (conjugate_displacement_at (δ:PSL2) g q).trans_le hDist
  refine ⟨e g2,e g3,hegen,?_⟩
  intro g hg
  rcases hg with rfl|rfl
  · exact hEvery g2 (Or.inl rfl)
  · exact hEvery g3 (Or.inr rfl)

end WP.V5.Stage1.PantsEndpointPair
