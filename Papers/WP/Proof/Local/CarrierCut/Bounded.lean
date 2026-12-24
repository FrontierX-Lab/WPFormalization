import Papers.WP.Proof.Local.CarrierCut.Descriptor

/-! An intermediate finite record whose physical box is a conclusion. Its
perimeter premise is supplied by the genuinely proved primitive-tuple budget
in the later actual-window and nonzero-fibre producers. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.Critical

theorem exists_bounded_boundary_record
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (Q : IntrinsicPiece (A.model g n X))
    (QD : IntrinsicRegionData (A.model g n X) Q)
    (BD : IntrinsicBoundaryData (A.model g n X) Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty)
    (L : ℝ) (hperim : boundaryLength Q.boundary≤L) :
    (boundaryCatalogue (A.model g n X) Q).card≤Q.model.boundaries ∧
    ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
      ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
        ∃ ho : T.orbitMem o X κ,
        (∑e,H.length (κ e))≤L ∧ (fun e=>H.length (κ e))∈cutLengthBox _ L ∧
        (∀ i : Fin Q.model.boundaries,∃!e,
          A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
        (∀ e,∃ i : Fin Q.model.boundaries,
          A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
        ∀ R : CutComponentRealization A T o X κ ho,
          ∀ _RD : ∀c,IntrinsicRegionData (A.model g n X) (R.piece c),
          ∃!c : Fin (T.cut o).components,
            (Q.point '' intrinsicInterior Q.model=(R.piece c).point '' intrinsicInterior (R.piece c).model) ∧
            (R.piece c).model.negativeEuler=Q.model.negativeEuler ∧
            (∀ e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c) := by
  obtain ⟨κ,o,ho,hlen,hslots,hedges,hR⟩:=exists_complete_boundary_record A T AC X Q QD BD hne
  have hsum:=hlen.trans hperim
  refine ⟨?_,κ,o,ho,hsum,cut_lengths_mem_box_of_sum κ L hsum,hslots,hedges,hR⟩
  exact Finset.card_image_le.trans_eq (by simp)

end WP.V5.CarrierCut
