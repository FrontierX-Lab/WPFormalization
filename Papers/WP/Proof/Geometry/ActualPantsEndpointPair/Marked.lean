import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Cuff
import Papers.WP.Proof.Local.CoreMarking.Admissible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.CoreMarking WP.V5.Local.BorderedWP
open WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.MarkedTwoCuspProof

lemma combine_unoriented_cuff (C q a b t d:PSL2)
    (hq:b=q*a*q⁻¹ ∨ b=q*a⁻¹*q⁻¹)
    (ht:C*a*C⁻¹=d*t*d⁻¹ ∨ C*a*C⁻¹=d*t⁻¹*d⁻¹) :
    let e:=(C*q*C⁻¹)*d
    C*b*C⁻¹=e*t*e⁻¹ ∨ C*b*C⁻¹=e*t⁻¹*e⁻¹ := by
  dsimp only
  rcases hq with hq|hq
  · rw [hq]
    rcases ht with ht|ht
    · left
      calc
        _=(C*q*C⁻¹)*(C*a*C⁻¹)*(C*q*C⁻¹)⁻¹:=by group
        _=_:=by rw [ht];group
    · right
      calc
        _=(C*q*C⁻¹)*(C*a*C⁻¹)*(C*q*C⁻¹)⁻¹:=by group
        _=_:=by rw [ht];group
  · rw [hq]
    rcases ht with ht|ht
    · right
      calc
        _=(C*q*C⁻¹)*(C*a*C⁻¹)⁻¹*(C*q*C⁻¹)⁻¹:=by group
        _=_:=by rw [ht];group
    · left
      calc
        _=(C*q*C⁻¹)*(C*a*C⁻¹)⁻¹*(C*q*C⁻¹)⁻¹:=by group
        _=_:=by rw [ht];group

/-- The genuine marked-reference boundary labels supply the physical
cuff conjugacy discarded by an older group-only normalization. All signed
unoriented branches and the original actual boundary axis are retained. -/
theorem actual_marked_boundary_normalization
    (Gamma:SurfaceGroup) (Q:PeripheralSystem Gamma 2) (bd:BoundarySystem Gamma 1)
    (R:CofiniteSurfaceGroup) (P:PeripheralSystem R.val 3) (pants:ReferencePants R P 0)
    (M:CoreMarking R Gamma P Q bd)
    (hInt:(interior (CoreCover.coreDomain Gamma.val.group)).Nonempty)
    (hFinite:convexCoreArea Gamma≠⊤) :
    ∃C:PSL2,Gamma.val.group.map (MulAut.conj C).toMonoidHom=
      (sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)).val.group ∧
      ∃d∈(sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)).val.group,
        C*((bd.axis 0).deck:PSL2)*C⁻¹=
          d*(QuotientGroup.mk (generatingWord (2*Real.cosh (bd.lengths 0/4)) 1):PSL2)*d⁻¹ ∨
        C*((bd.axis 0).deck:PSL2)*C⁻¹=
          d*(QuotientGroup.mk (generatingWord (2*Real.cosh (bd.lengths 0/4)) 1):PSL2)⁻¹*d⁻¹ := by
  let rho:=M.markedRepresentation hInt hFinite
  obtain ⟨C,hC,d,hd,hCuff⟩:=marked_two_cusp_conjugacy R P pants bd.lengths bd.lengths_pos rho
  have hImage:markedImage rho=Gamma:=M.markedImage_eq hInt hFinite
  change (markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=_ at hC
  rw [hImage] at hC
  obtain ⟨q,hq⟩:=M.boundary_labels (0:Fin 1)
  have hq':((bd.axis 0).deck:PSL2)=
      (q:PSL2)*rho.val.hom (P.generator 2)*(q:PSL2)⁻¹ ∨
      ((bd.axis 0).deck:PSL2)=
      (q:PSL2)*(rho.val.hom (P.generator 2))⁻¹*(q:PSL2)⁻¹ := by
    rcases hq with hq|hq
    · left
      exact congrArg (fun g:Deck Gamma=>(g:PSL2)) hq
    · right
      exact congrArg (fun g:Deck Gamma=>(g:PSL2)) hq
  let e:=(C*(q:PSL2)*C⁻¹)*d
  have he:e∈(sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)).val.group := by
    apply Subgroup.mul_mem _ _ hd
    rw [←hC]
    exact Subgroup.mem_map.mpr ⟨q,q.property,rfl⟩
  have hw:generatingWord (2*Real.cosh (bd.lengths 0/4)) 1=
      WP.V5.Task2.CriticalMoving.parabolicA (2*Real.cosh (bd.lengths 0/4))*
      WP.V5.Task2.CriticalMoving.parabolicB (2*Real.cosh (bd.lengths 0/4)) := by
    change _^1*_= _
    rw [pow_one]
  rw [←hw] at hCuff
  exact ⟨C,hC,e,he,combine_unoriented_cuff C q _ _ _ d hq' hCuff⟩

end WP.V5.Stage1.PantsEndpointPair
