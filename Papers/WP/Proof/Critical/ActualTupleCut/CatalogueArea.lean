import Papers.WP.Proof.Local.JointAreaSource.ActualArea
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Perimeter

/-! Actual connected catalogues: the area estimate is consumed from the
independent whole graph-side proof. Perimeter is not used to infer area. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.ActualTupleCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint FinitePrimitive

theorem supporting_catalogue_area_euler (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (s : Finset B.curves.Primitive) (hs : s.Nonempty)
    (hconn : IsPreconnected (carrier B s))
    (hNon : 2 ≤ s.card ∨ ∃γ∈s,¬SimpleTrace B γ)
    (S : SupportingPieceData B s) :
    S.piece.model.surface.area univ≤2*ENNReal.ofReal (∑γ∈s,B.curves.length γ) ∧
      Real.pi*(S.piece.model.negativeEuler:ℝ)≤∑γ∈s,B.curves.length γ ∧
      0<S.piece.model.negativeEuler ∧
      S.piece.model.boundaries≤S.piece.model.negativeEuler+2 := by
  let : PreconnectedSpace (catalogueNetwork B hc l s).support :=
    catalogueNetwork_preconnected B hc l s hconn
  have ha:=JointAreaSource.actual_catalogue_area_le_twice_original_periods B hc l s
    (catalogueBasepoint B s hs) (catalogueBasepoint_mem B s hs) hNon
  have he:=JointAreaAssembly.actual_catalogue_area_eq_supportingPieceData B hc l s
    (catalogueBasepoint B s hs) (catalogueBasepoint_mem B s hs) hNon S
  rw [he] at ha
  have hsum : 0≤∑γ∈s,B.curves.length γ :=
    Finset.sum_nonneg (fun γ _=>(B.curves.representative γ).period_pos.le)
  have hnum : Real.pi*(S.piece.model.negativeEuler:ℝ)≤∑γ∈s,B.curves.length γ := by
    have ht:=ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ha
    rw [S.piece.model.gauss_bonnet] at ht
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hsum,
      ENNReal.toReal_ofReal (by positivity : 0≤2*Real.pi*(S.piece.model.negativeEuler:ℝ))] at ht
    nlinarith
  have hI : (intrinsicInterior S.piece.model).Nonempty := by
    obtain ⟨γ,hγ⟩:=hs
    obtain ⟨p,hp⟩:=primitive_trace_nonempty B γ
    obtain ⟨q,hq,_⟩:=S.contains γ hγ hp
    exact ⟨q,hq⟩
  have hpos:=NonsimpleArea.negativeEuler_pos_of_intrinsicInterior_nonempty S.piece.model hI
  have hEuler:=S.piece.model.euler_eq
  exact ⟨ha,hnum,hpos,by omega⟩

end WP.V5.Stage1.ActualTupleCut
