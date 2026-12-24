import Papers.WP.Proof.Local.MatchingNormalization.Finite
import Papers.WP.Proof.Local.ConnectedCutIndex.Index
import Papers.WP.Proof.External.MirzakhaniIntegration

/-! ALL actual cut classes and WHOLE matchings, normalized by their SAME
full orientation index. Ordinary cut classification is used, not assumed counts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.ConnectedIndex
open WP.External WP.V5.CutMatching WP.V5.MatchingNormalization
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
  {n r:ℕ}(D:MulticurveCutData n r)
  (hConnected:D.ConnectedWithin Finset.univ)(g:ℕ)
  (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
  (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

include hConnected hEuler st in
/-- Exact whole-groupoid normalization, including every original cusp label,
actual edge orientation and loop reversal. NN weights may be infinite. -/
theorem connected_class_matching_NN_normalization (value:ℝ≥0∞) :
    let _ : ∀o:T.Orbit g n r,Fintype ((T.cut o).Isomorphism D):=
      fun o=>isomorphismFintype (T.cut o) D
    (∑o:T.Orbit g n r,T.coefficient o*(∑_I:(T.cut o).Isomorphism D,value))=value := by
  dsimp only
  let inst (o:T.Orbit g n r):Fintype ((T.cut o).Isomorphism D):=isomorphismFintype (T.cut o) D
  obtain ⟨o0,⟨J⟩⟩:=T.cut_realizes D st hConnected hEuler
  let I0:=J.symm
  have hsingle:(∑o:T.Orbit g n r,T.coefficient o*(∑_I:(T.cut o).Isomorphism D,value))=
      T.coefficient o0*(∑_I:(T.cut o0).Isomorphism D,value):=by
    apply Finset.sum_eq_single o0
    · intro o _ho hne
      have hz:(∑_I:(T.cut o).Isomorphism D,value)=0:=by
        apply Finset.sum_eq_zero
        intro I _hI
        exact False.elim (hne (T.cut_classifies o o0 ⟨I.trans I0.symm⟩))
      rw [hz,mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_univ o0))
  rw [hsingle]
  have hc:Fintype.card ((T.cut o0).Isomorphism D)=D.orientationStabilizerIndex:=by
    simpa only [Nat.card_eq_fintype_card] using
      connected_matching_card D hConnected (T.cut o0) I0
  rw [MulticurveTopology.coefficient,I0.orientationStabilizerIndex_eq,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,←mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast D.orientationStabilizerIndex_pos.ne') (by simp),one_mul]

include hConnected hEuler st in
/-- The real signed coefficient has the SAME exact normalization. -/
theorem connected_class_matching_signed_normalization (value:ℝ) :
    let _ : ∀o:T.Orbit g n r,Fintype ((T.cut o).Isomorphism D):=
      fun o=>isomorphismFintype (T.cut o) D
    (∑o:T.Orbit g n r,(T.coefficient o).toReal*(∑_I:(T.cut o).Isomorphism D,value))=value := by
  dsimp only
  let inst (o:T.Orbit g n r):Fintype ((T.cut o).Isomorphism D):=isomorphismFintype (T.cut o) D
  obtain ⟨o0,⟨J⟩⟩:=T.cut_realizes D st hConnected hEuler
  let I0:=J.symm
  have hsingle:(∑o:T.Orbit g n r,(T.coefficient o).toReal*(∑_I:(T.cut o).Isomorphism D,value))=
      (T.coefficient o0).toReal*(∑_I:(T.cut o0).Isomorphism D,value):=by
    apply Finset.sum_eq_single o0
    · intro o _ho hne
      have hz:(∑_I:(T.cut o).Isomorphism D,value)=0:=by
        apply Finset.sum_eq_zero
        intro I _hI
        exact False.elim (hne (T.cut_classifies o o0 ⟨I.trans I0.symm⟩))
      rw [hz,mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_univ o0))
  rw [hsingle]
  have hc:Fintype.card ((T.cut o0).Isomorphism D)=D.orientationStabilizerIndex:=by
    simpa only [Nat.card_eq_fintype_card] using
      connected_matching_card D hConnected (T.cut o0) I0
  rw [MulticurveTopology.coefficient,I0.orientationStabilizerIndex_eq,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast D.orientationStabilizerIndex_pos.ne'),one_mul]

end WP.V5.ConnectedIndex
