import Papers.WP.Proof.Local.CarrierCut.Catalogue
import Papers.WP.Proof.Local.ActualSlot.Cut

/-! Actual carrier-to-selected-cut coverage. The SAME-image component and
all-edge-star are conclusions of the complete physical boundary construction,
not new premises or fields. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.Critical.ShortConfiguration WP.V5.Local.ActualSlot

/-- The full physical frontier equals exactly the deduplicated cut trace,
including both formal sides of a self-gluing before deduplication. -/
theorem boundary_cut_frontier
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {g n r : ℕ} (X : G.Moduli g n (fun _=>0))
    (Q : IntrinsicPiece (A.model g n X)) (QD : IntrinsicRegionData (A.model g n X) Q)
    (κ : Fin r→H.Primitive g n X)
    (hcover : ∀γ,γ∈boundaryCatalogue (A.model g n X) Q↔∃e,A.primitiveEquiv g n X (κ e)=γ) :
    frontier (Q.point '' intrinsicInterior Q.model)=
      ⋃e,(A.model g n X).curves.trace (A.primitiveEquiv g n X (κ e)) := by
  rw [QD.frontier_image]
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨e,he⟩:=(hcover _).mp (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact ⟨e,by simpa only [he] using hi⟩
  · rintro ⟨e,he⟩
    obtain ⟨i,_,hie⟩:=Finset.mem_image.mp ((hcover _).mpr ⟨e,rfl⟩)
    exact ⟨i,by simpa only [←hie] using he⟩

/-- A genuine intrinsic carrier is recorded by its actual ordered boundary
cut. Every normal realization of that SAME ordered cut has one unique
SAME-image component, and every edge touches that component. Neither image
matching nor star incidence nor a physical cutoff is a premise. -/
theorem exists_complete_boundary_record
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (Q : IntrinsicPiece (A.model g n X))
    (QD : IntrinsicRegionData (A.model g n X) Q)
    (BD : IntrinsicBoundaryData (A.model g n X) Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty) :
    ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
      ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
        ∃ ho : T.orbitMem o X κ,
        (∑e,H.length (κ e))≤boundaryLength Q.boundary ∧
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
  obtain ⟨κ,o,ho,hlen,hside,hedge,hcatalog⟩:=exists_boundary_cut A T AC X Q BD
  refine ⟨κ,o,ho,hlen,hside,hedge,?_⟩
  intro R RD
  let U:=Q.point '' intrinsicInterior Q.model
  have hf:=boundary_cut_frontier A X Q QD κ hcatalog
  have hav : U⊆cutComplement A κ := by
    intro p hp e he
    have hfr : p∈frontier U := hf.symm ▸ mem_iUnion.mpr ⟨e,he⟩
    exact hfr.2 (Q.image_open.interior_eq.symm ▸ hp)
  obtain ⟨c,hc,hunique⟩:=open_region_eq_actual_cut_piece R U Q.image_open
    Q.image_connected hne hav hf.subset
  have hEuler : (R.piece c).model.negativeEuler=Q.model.negativeEuler := by
    apply negativeEuler_eq_of_area_eq
    exact (RD c).area_image.symm.trans ((congrArg (A.model g n X).surface.area hc.symm).trans QD.area_image)
  have hstar:=cut_edges_touch_component A AC o X κ ho R c Q QD (RD c) hc
    (fun e=>by obtain ⟨i,hi⟩:=hedge e; exact ⟨i,hi.symm⟩)
  refine ⟨c,⟨hc,hEuler,hstar⟩,?_⟩
  intro d hd
  exact hunique d hd.1

end WP.V5.CarrierCut
