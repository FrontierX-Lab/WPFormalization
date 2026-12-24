import Papers.WP.Proof.Local.TwoRootCatalogue.Catalogue
import Papers.WP.Proof.Local.FullTwoCarrierMatching.WholeIndex

/-! Exact once-only ORIGINAL actual cut-class sum for a two-root nominal
descriptor. This consumes ordinary cut realization/classification; it does
not assume a class count, an actual WP identity or a limiting estimate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Stage1.RootedMatchingIndex
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} (E : MulticurveCutData n r)

/-- A fixed original descriptor has exactly one original catalogue class.
The complete rooted-matching fibre cancels its SAME full orientation index.
The two roots remain ordered and all original cusp labels are individual. -/
theorem actual_catalogue_ordered_root_weight_all
    (st : ∀v,WP.Stable (E.genus v) (E.boundaryCount v))
    (hc : E.ConnectedWithin Finset.univ)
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
  exact ordered_root_matching_NN_weight_all (T.cut o0) E (T.cut_connected o0)
    I0 rootsE value

end WP.V5.Stage1.FullJointMatching
