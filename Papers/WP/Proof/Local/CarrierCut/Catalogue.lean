import Papers.WP.Proof.Critical.ShortConfigurationRecordingPieceCut

/-! A complete physical boundary catalogue produces its actual ordered cut.
Only repeated ambient primitive classes are deduplicated; every original
formal side and its unique edge label are retained in the conclusion. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.Critical.ShortConfiguration

def boundaryCatalogue (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B) :
    Finset B.curves.Primitive :=
  Finset.univ.image (fun i=>Q.primitiveProjection (Q.boundary.curve i))

lemma boundaryCatalogue_simple (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B)
    (γ : B.curves.Primitive) (hγ : γ∈boundaryCatalogue B Q) : SimpleTrace B γ := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hγ
  exact Q.boundary_simple i

lemma boundaryCatalogue_disjoint (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B)
    (BD : IntrinsicBoundaryData B Q) (γ δ : B.curves.Primitive)
    (hγ : γ∈boundaryCatalogue B Q) (hδ : δ∈boundaryCatalogue B Q) (hne : γ≠δ) :
    Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hγ
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hδ
  exact BD.disjoint i j hne

lemma boundaryCatalogue_length_le (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B) :
    (∑γ∈boundaryCatalogue B Q,B.curves.length γ)≤boundaryLength Q.boundary := by
  let b:=fun i:Fin Q.model.boundaries=>Q.primitiveProjection (Q.boundary.curve i)
  let s:=boundaryCatalogue B Q
  calc
    _ ≤ ∑γ∈s,∑i∈Finset.univ.filter (fun i=>b i=γ),B.curves.length (b i) := by
      apply Finset.sum_le_sum
      intro γ hγ
      obtain ⟨i,_,he⟩:=Finset.mem_image.mp hγ
      rw [←he]
      exact Finset.single_le_sum (fun j _=>(B.curves.representative (b j)).period_pos.le)
        (by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; rfl)
    _ = ∑i:Fin Q.model.boundaries,B.curves.length (b i) :=
      Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=s) (g:=b)
        (fun i _=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) _
    _ = boundaryLength Q.boundary :=
      Finset.sum_congr rfl (fun i _=>Q.length_preserved (Q.boundary.curve i))

/-- Produces the true original ordered multicurve orbit and BOTH directions
of complete physical slot/edge coverage. No component-image equality, star,
cutoff or large-genus conclusion is assumed. -/
theorem exists_boundary_cut
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (Q : IntrinsicPiece (A.model g n X))
    (BD : IntrinsicBoundaryData (A.model g n X) Q) :
    ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
      ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
        T.orbitMem o X κ ∧
        (∑e,H.length (κ e))≤boundaryLength Q.boundary ∧
        (∀ i : Fin Q.model.boundaries,∃!e,
          A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
        (∀ e,∃ i : Fin Q.model.boundaries,
          A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
        (∀γ,γ∈boundaryCatalogue (A.model g n X) Q↔∃e,A.primitiveEquiv g n X (κ e)=γ) := by
  obtain ⟨κ,o,ho,hlen,hcover⟩:=exists_actual_cut_of_geodesics A T AC X
    (boundaryCatalogue (A.model g n X) Q) (boundaryCatalogue_simple _ Q)
    (fun γ hγ δ hδ hne=>boundaryCatalogue_disjoint _ Q BD γ δ hγ hδ hne)
  refine ⟨κ,o,ho,hlen.le.trans (boundaryCatalogue_length_le _ Q),?_,?_,hcover⟩
  · intro i
    obtain ⟨e,he⟩:=(hcover _).mp (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    refine ⟨e,he,?_⟩
    intro f hf
    exact T.orbit_injective o X κ ho ((A.primitiveEquiv g n X).injective (hf.trans he.symm))
  · intro e
    obtain ⟨i,_,he⟩:=Finset.mem_image.mp ((hcover _).mpr ⟨e,rfl⟩)
    exact ⟨i,he.symm⟩

end WP.V5.CarrierCut
