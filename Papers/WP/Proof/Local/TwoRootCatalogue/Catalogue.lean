import Papers.WP.Proof.Local.TwoRootCatalogue.Matching

/-! Exact once-only ORIGINAL actual cut-class sum for a two-root nominal
descriptor. This consumes ordinary cut realization/classification; it does
not assume a class count, an actual WP identity or a limiting estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.PairCatalogue
open WP.External WP.V5.Stage1.RootedMatchingIndex
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} (E : MulticurveCutData n r)

/-- The one-sided form needs no realization of a candidate nominal target.
At most one original class can contribute, and its full index cancels the
complete matching fibre. This is the form needed for the limsup estimate. -/
theorem actual_catalogue_ordered_root_weight_le (h3 : 3≤E.components)
    (rootsE : Fin 2→Fin E.components) (value : ℝ≥0∞) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∑'rootsD : Fin 2→Fin (T.cut o).components,
        ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value))≤value:=by
  classical
  by_cases h : ∃o : T.Orbit g n r,Nonempty ((T.cut o).Isomorphism E)
  · obtain ⟨o0,⟨I0⟩⟩:=h
    have hs : (∑o : T.Orbit g n r,T.coefficient o*
        (∑'rootsD : Fin 2→Fin (T.cut o).components,
          ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value))=
        T.coefficient o0*(∑'rootsD : Fin 2→Fin (T.cut o0).components,
          ∑'_I : RootedMatching (T.cut o0) E rootsD rootsE,value):=by
      apply Finset.sum_eq_single o0
      · intro o _ho hne
        have hz : (∑'rootsD : Fin 2→Fin (T.cut o).components,
            ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value)=0:=by
          apply ENNReal.tsum_eq_zero.mpr
          intro rootsD
          let _ : IsEmpty (RootedMatching (T.cut o) E rootsD rootsE):=
            ⟨fun I=>hne (T.cut_classifies o o0 ⟨I.val.trans I0.symm⟩)⟩
          simp
        rw [hz,mul_zero]
      · intro hn
        exact False.elim (hn (Finset.mem_univ o0))
    rw [hs,MulticurveTopology.coefficient]
    have hcard : (T.cut o0).components=E.components:=by
      simpa only [Fintype.card_fin] using Fintype.card_congr I0.vertexEquiv
    exact le_of_eq (ordered_root_matching_NN_weight (T.cut o0) E
      (T.cut_connected o0) (by omega) I0 rootsE value)
  · have hz : (∑o : T.Orbit g n r,T.coefficient o*
        (∑'rootsD : Fin 2→Fin (T.cut o).components,
          ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value))=0:=by
      apply Finset.sum_eq_zero
      intro o _ho
      have hi : (∑'rootsD : Fin 2→Fin (T.cut o).components,
          ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value)=0:=by
        apply ENNReal.tsum_eq_zero.mpr
        intro rootsD
        let _ : IsEmpty (RootedMatching (T.cut o) E rootsD rootsE):=
          ⟨fun I=>h ⟨o,⟨I.val⟩⟩⟩
        simp
      rw [hi,mul_zero]
    rw [hz]
    exact zero_le

/-- A fixed original descriptor has exactly one original catalogue class.
The complete rooted-matching fibre cancels its SAME full orientation index.
The two roots remain ordered and all original cusp labels are individual. -/
theorem actual_catalogue_ordered_root_weight
    (st : ∀v,WP.Stable (E.genus v) (E.boundaryCount v))
    (hc : E.ConnectedWithin Finset.univ) (h3 : 3≤E.components)
    (hEuler : (∑v : Fin E.components,E.genus v)+r+1=g+E.components)
    (rootsE : Fin 2→Fin E.components) (value : ℝ≥0∞) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∑'rootsD : Fin 2→Fin (T.cut o).components,
        ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value))=value:=by
  obtain ⟨o0,⟨J⟩⟩:=T.cut_realizes E st hc hEuler
  let I0:=J.symm
  have hsingle : (∑o : T.Orbit g n r,T.coefficient o*
      (∑'rootsD : Fin 2→Fin (T.cut o).components,
        ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value))=
      T.coefficient o0*(∑'rootsD : Fin 2→Fin (T.cut o0).components,
        ∑'_I : RootedMatching (T.cut o0) E rootsD rootsE,value):=by
    apply Finset.sum_eq_single o0
    · intro o _ho hne
      have hz : (∑'rootsD : Fin 2→Fin (T.cut o).components,
          ∑'_I : RootedMatching (T.cut o) E rootsD rootsE,value)=0:=by
        apply ENNReal.tsum_eq_zero.mpr
        intro rootsD
        have hi : IsEmpty (RootedMatching (T.cut o) E rootsD rootsE):=
          ⟨fun I=>hne (T.cut_classifies o o0 ⟨I.val.trans J⟩)⟩
        let _:=hi
        simp
      rw [hz,mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_univ o0))
  rw [hsingle,MulticurveTopology.coefficient]
  have hcard : (T.cut o0).components=E.components:=by
    simpa only [Fintype.card_fin] using Fintype.card_congr I0.vertexEquiv
  exact ordered_root_matching_NN_weight (T.cut o0) E (T.cut_connected o0)
    (by omega) I0 rootsE value

end WP.V5.Stage1.PairCatalogue
