import Papers.WP.Proof.Geometry.ActualPantsWaistAnchor.Endpoint
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.PantsWaistAnchor
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof

/-- Primitivity is transported in the FULL actual subgroup, including
powers and the identity. No free-homotopy-only membership is substituted. -/
lemma primitive_conjugate (H:Subgroup PSL2) (C g:PSL2) (hg:IsPrimitiveIn H g) :
    IsPrimitiveIn (H.map (MulAut.conj C).toMonoidHom) (C*g*C⁻¹) := by
  refine ⟨Subgroup.mem_map.mpr ⟨g,hg.1,rfl⟩,?_,?_⟩
  · intro he
    have hi:Function.Injective (MulAut.conj C):=(MulAut.conj C).injective
    exact hg.2.1 (hi (he.trans (map_one (MulAut.conj C).toMonoidHom).symm))
  · intro b hb m hm he
    obtain ⟨a,ha,rfl⟩:=Subgroup.mem_map.mp hb
    apply hg.2.2 a ha m hm
    apply (MulAut.conj C).injective
    rw [map_pow]
    exact he

lemma conjugate_group_back (H K:Subgroup PSL2) (C:PSL2)
    (he:H.map (MulAut.conj C).toMonoidHom=K) :
    K.map (MulAut.conj C⁻¹).toMonoidHom=H := by
  rw [←he,Subgroup.map_map]
  have hcomp:(MulAut.conj C⁻¹).toMonoidHom.comp (MulAut.conj C).toMonoidHom=MonoidHom.id PSL2 := by
    ext g
    change C⁻¹*(C*g*C⁻¹)*(C⁻¹)⁻¹=g
    group
  rw [hcomp,Subgroup.map_id]

lemma actual_projected_pair_generates (w:ℝ) (δ:(sourceHom w).range) :
    Subgroup.closure ({(QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w 2*δ):PSL2),
      (QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w 3*δ):PSL2)}:Set PSL2)=
      (sourcePSLHom w).range := by
  let pi:SL(2,ℝ)→*PSL2:=QuotientGroup.mk' (Subgroup.center SL(2,ℝ))
  have him:({(QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w 2*δ):PSL2),
      (QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w 3*δ):PSL2)}:Set PSL2)=
    pi '' ({(δ:SL(2,ℝ))⁻¹*generatingWord w 2*δ,(δ:SL(2,ℝ))⁻¹*generatingWord w 3*δ}:Set SL(2,ℝ)) := by
    rw [image_pair]
    rfl
  rw [him,←MonoidHom.map_closure,actual_pair_conjugates_generate,sourcePSLHom_range,sourceHom_range]

lemma actual_projected_pair_primitive (w:ℝ) (hw:2<w) (δ:(sourceHom w).range)
    (n:ℕ) : IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
      (QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w n*δ):PSL2) := by
  let d:PSL2:=QuotientGroup.mk (δ:SL(2,ℝ))
  have hd:d∈(parabolicSurfaceGroup w hw).val.group:=by
    change d∈(sourcePSLHom w).range
    rw [sourcePSLHom_range]
    exact Subgroup.mem_map.mpr ⟨δ,by rw [←sourceHom_range];exact δ.property,rfl⟩
  have he:(parabolicSurfaceGroup w hw).val.group.map (MulAut.conj d⁻¹).toMonoidHom=
      (parabolicSurfaceGroup w hw).val.group :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((parabolicSurfaceGroup w hw).val.group.le_normalizer
        ((parabolicSurfaceGroup w hw).val.group.inv_mem hd))
  have hp:=primitive_conjugate _ d⁻¹ _ (actual_generating_word_primitive w hw n)
  rw [he] at hp
  have heq:(QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w n*δ):PSL2)=
      d⁻¹*(QuotientGroup.mk (generatingWord w n):PSL2)*(d⁻¹)⁻¹ := by
    simp only [d,QuotientGroup.mk_mul,QuotientGroup.mk_inv,inv_inv]
  rwa [heq]

end WP.V5.Stage1.PantsEndpointPair
