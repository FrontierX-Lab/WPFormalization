import Papers.WP.Proof.Local.TwoRootCatalogue.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.TwoCarrierExactWP
open WP.External WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.PairCatalogue
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
 {g n r:ℕ}(E:MulticurveCutData n r)

/-- Ordinary exact admissibility of a finite cut descriptor at fixed genus. -/
def CutAdmissible:Prop:=
 (∀v,WP.Stable (E.genus v) (E.boundaryCount v))∧
 E.ConnectedWithin Finset.univ∧
 (∑v:Fin E.components,E.genus v)+r+1=g+E.components

/-- An actual catalogue isomorphism proves every ordinary admissibility
condition; these conditions are not result/realization fields. -/
theorem cutAdmissible_of_actual (o:T.Orbit g n r)(I:(T.cut o).Isomorphism E):
    CutAdmissible (g:=g) E := by
  refine ⟨?_,?_,?_⟩
  · intro v
    have hst:=T.cut_stable o (I.vertexEquiv.symm v)
    change WP.Stable ((T.cut o).genus (I.symm.vertexEquiv v))
      ((T.cut o).boundaryCount (I.symm.vertexEquiv v)) at hst
    rw [I.symm.genus_eq v,←I.symm.boundaryCount_eq v] at hst
    exact hst
  · have hc:=I.connectedWithin Finset.univ (T.cut_connected o)
    simpa only [MulticurveCutData.Isomorphism.vertices,Finset.map_univ_equiv] using hc
  · have hs:(∑v:Fin (T.cut o).components,(T.cut o).genus v)=∑v:Fin E.components,E.genus v:=
      Fintype.sum_equiv I.vertexEquiv _ _ (fun v=>(I.genus_eq v).symm)
    have hcomp:(T.cut o).components=E.components:=by
      simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
    have he:=T.cut_euler o
    omega

/-- Exact original class normalization, INCLUDING the zero contribution of
unrealizable genus/cusp data. All root preimages and full flips are retained. -/
theorem actual_catalogue_admissible_weight (h3:3≤E.components)
    (roots:Fin 2→Fin E.components)(value:ℝ≥0∞):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'_:RootedMatching (T.cut o) E rho roots,value))=
    if CutAdmissible (g:=g) E then value else 0 := by
  by_cases h:CutAdmissible (g:=g) E
  · rw [ite_eq_left h]
    exact actual_catalogue_ordered_root_weight T E h.1 h.2.1 h3 h.2.2 roots value
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro o _ho
    have hz:(∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'_:RootedMatching (T.cut o) E rho roots,value)=0:=by
      apply ENNReal.tsum_eq_zero.mpr
      intro rho
      let _ : IsEmpty (RootedMatching (T.cut o) E rho roots):=
        ⟨fun I=>h (cutAdmissible_of_actual T E o I.val)⟩
      simp only [tsum_empty]
    rw [hz,mul_zero]

end WP.V5.Stage1.TwoCarrierExactWP
