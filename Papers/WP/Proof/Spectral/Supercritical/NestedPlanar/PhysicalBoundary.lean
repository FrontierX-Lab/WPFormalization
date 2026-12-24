import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Bounds
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutVolumeBound
import Papers.WP.Proof.Critical.CutGraphData

/-! The literal physical boundary error for the SAME actual cut. Every cusp
and both formal sides of every edge are preserved, including loops. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanar
open _root_.WP.External _root_.WP.RandomGeometry _root_.WP.Critical Set

lemma cut_zero_volume_product {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {n r:ℕ}(D:MulticurveCutData n r)
    (hs:∀c,Stable (D.genus c) (D.boundaryCount c)):
    D.volumeProduct G (fun _=>0)=∏c,volumeModel P (D.genus c) (D.boundaryCount c):=by
  unfold MulticurveCutData.volumeProduct
  apply Finset.prod_congr rfl
  intro c _
  have hz:D.boundaryLengths (fun _=>0) c=(fun _=>0):=by
    funext i
    unfold MulticurveCutData.boundaryLengths
    cases (Fintype.equivFin (D.Boundary c)).symm i <;> rfl
  rw [hz]
  exact Geometry.cuspVolume_eq_volumeModel P G _ _ (hs c)

/-- No bounded topological type list is used: the individual component V0
factors are retained, so this estimate is suitable for ALL nested cusp types. -/
theorem actual_cut_volume_product_boundary_upper {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {n r:ℕ}(D:MulticurveCutData n r)
    (hs:∀c,Stable (D.genus c) (D.boundaryCount c))
    (hn:∀c,1≤D.boundaryCount c)(x:Fin r→ℝ)(hx:∀i,0≤x i):
    D.volumeProduct G x≤Real.exp (∑i,x i)*D.volumeProduct G (fun _=>0):=by
  have hb (c:Fin D.components):wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)≤
      Real.exp ((∑i,D.boundaryLengths x c i)/2)*volumeModel P (D.genus c) (D.boundaryCount c):=by
    rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hs c)
      (multicurve_boundaryLengths_nonneg D x hx c)]
    exact boundaryVolumeModel_stable_upper P _ _ (hs c) (hn c) _ (multicurve_boundaryLengths_nonneg D x hx c)
  calc
    _≤∏c,Real.exp ((∑i,D.boundaryLengths x c i)/2)*volumeModel P (D.genus c) (D.boundaryCount c):=
      Finset.prod_le_prod₀ (fun _ _=>ENNReal.toReal_nonneg) (fun c _=>hb c)
    _=(∏c,Real.exp ((∑i,D.boundaryLengths x c i)/2))*∏c,volumeModel P (D.genus c) (D.boundaryCount c):=
      Finset.prod_mul_distrib
    _=_:=by rw [multicurve_boundary_exp_product,cut_zero_volume_product G D hs]

/-- On the SAME actual two-edge orbit, each length <=delta gives precisely
exp(2 delta), with both original boundary copies retained. The stable and
nonempty component boundaries are internally supplied from T.cut. -/
theorem actual_two_edge_boundary_error {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}(o:T.Orbit g n 2)(delta:ℝ)(x:Fin 2→ℝ)
    (hx:∀i,x i∈Icc (0:ℝ) delta):
    (T.cut o).volumeProduct G x≤Real.exp (2*delta)*(T.cut o).volumeProduct G (fun _=>0):=by
  have hs:=T.cut_stable o
  have hb:=actual_cut_volume_product_boundary_upper G (T.cut o) hs
    (CutGraphData.boundaryCount_pos (T.cut o) (by norm_num) (T.cut_connected o)) x (fun i=>(hx i).1)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _
    (by unfold MulticurveCutData.volumeProduct;exact Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
  apply Real.exp_le_exp.mpr
  rw [Fin.sum_univ_two]
  linarith [(hx 0).2,(hx 1).2]

end WP.V5.Stage1.NestedPlanar
