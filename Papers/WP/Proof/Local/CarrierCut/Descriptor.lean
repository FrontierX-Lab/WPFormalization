import Papers.WP.Proof.Local.CarrierCut.Coverage
import Papers.WP.Proof.Critical.ActualRecording.SupportStar
import Papers.WP.Proof.Critical.CutBoxIntegral

/-! Exact actual slot descriptors and physical boxes for the produced cut.
Large-genus allocation remains a transparent implication from the original
carrier Euler complexity; it is not inferred from physical perimeter. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.CutSlot WP.V5.Stage1.ActualRecording WP.Critical

lemma cut_lengths_mem_box_of_sum
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {g n r : ℕ}
    {X : G.Moduli g n (fun _=>0)} (κ : Fin r→H.Primitive g n X)
    (L : ℝ) (hlen : (∑e,H.length (κ e))≤L) :
    (fun e=>H.length (κ e))∈cutLengthBox r L := by
  refine ⟨fun e=>(H.length_pos (κ e)).le,fun e=>?_⟩
  exact (Finset.single_le_sum (fun i _=>(H.length_pos (κ i)).le) (Finset.mem_univ e)).trans hlen

/-- The original positive slot pattern is read on the SAME actual selected
component, keeping both loop sides and one twist factor per actual cut edge.
The area/Euler large-genus input is isolated and remains upstream. -/
theorem selected_record_descriptor
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _=>0))
    (κ : Fin r→H.Primitive g n X) (ho : T.orbitMem o X κ)
    (R : CutComponentRealization A T o X κ ho) (c : Fin (T.cut o).components)
    (Q : IntrinsicPiece (A.model g n X))
    (hEuler : (R.piece c).model.negativeEuler=Q.model.negativeEuler)
    (hstar : ∀e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c)
    (hlarge : Q.model.negativeEuler+2<g) :
    ∃ hExt : ∃i,oppositeVertex (T.cut o) c (R.halfSideEquiv c) i≠c,
      (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExt).AdmissibleAllocation g n
        ((T.cut o).genus c) (cuspCount (T.cut o) c)
        (blockGenus (T.cut o) c (R.halfSideEquiv c))
        (blockCusps (T.cut o) c (R.halfSideEquiv c)) ∧
      r+(toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExt).selfPairs=
        (R.piece c).model.boundaries ∧
      (∀i:Fin (R.piece c).model.boundaries,
        (R.piece c).model.curves.length ((R.piece c).boundary.curve i)=
          (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExt).slotLengths
            (fun e=>H.length (κ (edgeKey (T.cut o) c (R.halfSideEquiv c) hExt e))) i) ∧
      (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExt).twistJacobian
        (fun e=>H.length (κ (edgeKey (T.cut o) c (R.halfSideEquiv c) hExt e)))=
          ∏e:Fin r,H.length (κ e) := by
  have he:=(R.piece c).model.euler_eq
  have hg:=R.genus_eq c
  have hgen : (T.cut o).genus c+(R.piece c).model.boundaries<g := by omega
  obtain ⟨hExt,hAlloc⟩:=actual_orbit_large_genus_allocation T o c (R.halfSideEquiv c) hstar hgen
  refine ⟨hExt,hAlloc,edge_count_add_pairs _ _ _ hstar hExt,?_,?_⟩
  · intro i
    exact (actual_slot_physical_length A T o X κ ho R c i).trans
      (slotLengths_eq (T.cut o) c (R.halfSideEquiv c) hExt (fun e=>H.length (κ e)) i).symm
  · exact twistJacobian_eq (T.cut o) c (R.halfSideEquiv c) hExt hstar (fun e=>H.length (κ e))

end WP.V5.CarrierCut
