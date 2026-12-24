import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Normalized
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.PantsWaistAnchor
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Spectral.MarkedTwoCuspProof

/-- The actual original peripheral conjugacy, including inverse, normalizes
EVERY point of that physical waist, not merely one chosen marked point. -/
lemma normalize_physical_cuff_endpoint (Gamma:SurfaceGroup) (r:PSLAxis Gamma)
    (s:ℝ) (hs:0<s) (C:PSL2)
    (hC:Gamma.val.group.map (MulAut.conj C).toMonoidHom=
      (sourceParabolicAtWaist s hs).val.group)
    (hCuff:∃d∈(sourceParabolicAtWaist s hs).val.group,
      C*(r.deck:PSL2)*C⁻¹=d*(QuotientGroup.mk (generatingWord (2*Real.cosh (s/4)) 1):PSL2)*d⁻¹ ∨
      C*(r.deck:PSL2)*C⁻¹=d*(QuotientGroup.mk (generatingWord (2*Real.cosh (s/4)) 1):PSL2)⁻¹*d⁻¹)
    (p:ℍ) (hp:p∈range r.axis) :
    ∃A:PSL2,Gamma.val.group.map (MulAut.conj A).toMonoidHom=
      (sourceParabolicAtWaist s hs).val.group ∧ A • p∈range (waistAxis s hs) := by
  obtain ⟨d,hd,hcuff⟩:=hCuff
  have hpAxis:p∈axisSet (r.deck:PSL2):=by
    rw [axisSet_eq_range _ r.axis r.isometry r.period r.period_pos r.translates]
    exact hp
  have hCp:C • p∈axisSet (C*(r.deck:PSL2)*C⁻¹) := by
    rw [conjugate_axisSet]
    exact ⟨p,hpAxis,rfl⟩
  have hdp:d⁻¹ • (C • p)∈axisSet
      (QuotientGroup.mk (generatingWord (2*Real.cosh (s/4)) 1):PSL2) := by
    rcases hcuff with he|he
    · rw [he,conjugate_axisSet] at hCp
      obtain ⟨x,hx,hxp⟩:=hCp
      have hxEq:d⁻¹ • (C • p)=x:=by rw [←hxp,inv_smul_smul]
      rwa [hxEq]
    · rw [he,conjugate_axisSet,inverse_axisSet] at hCp
      obtain ⟨x,hx,hxp⟩:=hCp
      have hxEq:d⁻¹ • (C • p)=x:=by rw [←hxp,inv_smul_smul]
      rwa [hxEq]
  have haxis:axisSet (QuotientGroup.mk (generatingWord (2*Real.cosh (s/4)) 1):PSL2)=
      range (waistAxis s hs):=
    axisSet_eq_range _ _ (waistAxis_isometry s hs) s hs (actual_AB_axis_translates s hs)
  have hnorm:(sourceParabolicAtWaist s hs).val.group.map (MulAut.conj d⁻¹).toMonoidHom=
      (sourceParabolicAtWaist s hs).val.group:=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((sourceParabolicAtWaist s hs).val.group.le_normalizer
        ((sourceParabolicAtWaist s hs).val.group.inv_mem hd))
  refine ⟨d⁻¹*C,?_,?_⟩
  · have hcomp:(MulAut.conj (d⁻¹*C)).toMonoidHom=
        (MulAut.conj d⁻¹).toMonoidHom.comp (MulAut.conj C).toMonoidHom:=by
      ext g
      change (d⁻¹*C)*g*(d⁻¹*C)⁻¹=d⁻¹*(C*g*C⁻¹)*(d⁻¹)⁻¹
      group
    rw [hcomp,←Subgroup.map_map,hC,hnorm]
  · rw [mul_smul,←haxis]
    exact hdp

/-- ONE physical [d,S] budget before every genuine marked cuff/group and
every point on its WHOLE actual lift. No cutoff/displacement field is input. -/
theorem uniform_physical_cuff_endpoint_pair (d S:ℝ) (hd:0<d) :
    ∃K:ℝ,0<K ∧ ∀s∈Icc d S,∀hs:0<s,∀(Gamma:SurfaceGroup)(r:PSLAxis Gamma)(C:PSL2),
      Gamma.val.group.map (MulAut.conj C).toMonoidHom=(sourceParabolicAtWaist s hs).val.group→
      (∃d∈(sourceParabolicAtWaist s hs).val.group,
        C*(r.deck:PSL2)*C⁻¹=d*(QuotientGroup.mk (generatingWord (2*Real.cosh (s/4)) 1):PSL2)*d⁻¹ ∨
        C*(r.deck:PSL2)*C⁻¹=d*(QuotientGroup.mk (generatingWord (2*Real.cosh (s/4)) 1):PSL2)⁻¹*d⁻¹)→
      ∀p∈range r.axis,∃g2 g3:PSL2,Subgroup.closure ({g2,g3}:Set PSL2)=Gamma.val.group ∧
        ∀g∈({g2,g3}:Set PSL2),IsPrimitiveIn Gamma.val.group g ∧ IsAxial g ∧ dist p (g • p)≤K := by
  obtain ⟨K,hK,h⟩:=uniform_normalized_endpoint_pair d S hd
  refine ⟨K,hK,?_⟩
  intro s hs hspos Gamma r C hC hcuff p hp
  obtain ⟨A,hA,hpA⟩:=normalize_physical_cuff_endpoint Gamma r s hspos C hC hcuff p hp
  exact h s hs hspos Gamma.val.group A hA p hpA

end WP.V5.Stage1.PantsEndpointPair
