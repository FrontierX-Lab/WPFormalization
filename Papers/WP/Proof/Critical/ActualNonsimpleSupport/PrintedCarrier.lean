import Papers.WP.Proof.Critical.ActualNonsimpleSupport.WholeCarrier

/-! The original normalized carrier of Appendix N. Its labels and
filling are on the same original marked cut used for WP integration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Classical UpperHalfPlane MatrixGroups

universe u v w

namespace WP.V5.Stage1.NonsimpleArea
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CarrierSourceExistence WP.V5.CutFillingPrimitive
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel FiniteCut WP.Geometry.HyperbolicCusps

/-- The actual normalized carrier used in the orbital record. Each
inherited cusp is labeled by its original ambient cusp and each positive
circle by its own cut half-side, including coincident ambient waists.
The chosen original primitive genuinely fills this very cut component. -/
theorem original_normalized_carrier_on_actual_cut
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (hcA : CompleteAmbient A)
    {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (β : Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hStable : Stable g n) (γ : (A.model g n X).curves.Primitive)
    (hNonsimple : ¬ SimpleTrace (A.model g n X) γ) :
    let B := A.model g n X
    let l := chosenSourceLift B.surface
    ∃ q : StarRecord B (hcA g n X) l β,
      let D := recordDescriptor B (hcA g n X) l q.catalogue q.simple q.disjoint β
      let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
      let Y := Q.point '' intrinsicInterior Q.model
      let m := Q.model.negativeEuler
      MinimalCarrierImage B γ Y ∧
      1 ≤ m ∧ m = 2 * Q.model.genus + Q.model.cusps + Q.model.boundaries - 2 ∧
      Nonempty (Fin Q.model.cusps ≃ {j : Fin n // D.cuspVertex j = q.root}) ∧
      (∃ e : Fin Q.model.boundaries ≃ {p : Fin q.catalogue.card × Fin 2 // D.edgeVertex p = q.root},
        ∀ i : Fin Q.model.boundaries,
          let c := sourceCurve B (hcA g n X) l (nativeEdges B (hcA g n X) l q.catalogue)
            (e i).val.1
          Q.primitiveProjection (Q.boundary.curve i) = c ∧
          Q.model.curves.length (Q.boundary.curve i) = B.curves.length c ∧
          0 < B.curves.length c) ∧
      ∃ a : Q.model.curves.Primitive,
        Q.primitiveProjection a = γ ∧
        Q.model.curves.trace a ⊆ intrinsicInterior Q.model ∧
        FullFilling Q.model Q.boundary a := by
  intro B l
  let hc := hcA g n X
  obtain ⟨q,hMin,_⟩ := exists_actual_nonsimple_record_whole_carrier_threshold
    A hcA W0 X β hStable γ hNonsimple
  let Q := recordPiece B hc l q.catalogue q.simple q.disjoint β q.root
  let κ := nativeEdges B hc l q.catalogue
  let hi := nativeEdges_injective B hc l q.catalogue
  let hs := nativeEdges_simple B hc l q.catalogue q.simple
  let hd := nativeEdges_disjoint B hc l q.catalogue q.disjoint
  have hContains : B.curves.trace γ ⊆ Q.point '' intrinsicInterior Q.model := hMin.1
  obtain ⟨p,hp⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
  obtain ⟨y,hy,_⟩ := hContains hp
  have hPos := negativeEuler_pos_of_intrinsicInterior_nonempty Q.model ⟨y,hy⟩
  have hEuler := Q.model.euler_eq
  refine ⟨q,hMin,hPos,?_,⟨cuspEquiv B hc l κ hi hs hd β q.root⟩,?_,?_⟩
  · change Q.model.negativeEuler =
      2 * Q.model.genus + Q.model.cusps + Q.model.boundaries - 2
    omega
  · refine ⟨halfSideEquiv B hc l κ hi hs hd β q.root, fun i => ⟨?_,?_,?_⟩⟩
    · exact boundary_eq B hc l κ hi hs hd β q.root i
    · exact slot_period B hc l κ hi hs hd β q.root i
    · exact (B.curves.representative _).period_pos
  · obtain ⟨a,ha⟩ := Q.lift_interior γ hContains
    have hA : ¬ SimpleTrace B (Q.primitiveProjection a) := ha.symm ▸ hNonsimple
    have hFill := (record_fullFilling_iff_minimum W0 B hc (SB.regularity g n hStable X) l β q a).mpr
      ⟨hA,ha.symm ▸ hMin⟩
    refine ⟨a,ha,?_,hFill⟩
    let F := MarkedCut.orderedCut l.group κ
    let z := componentPoint B hc l κ hi hs hd β q.root
    have hz : z ∈ cutOpen l.group F := GlobalFactory.lift_mem l.group F _
    exact sourcePiece_nonsimple_interior B hc l F
      (MarkedCut.orderedCut_simple l.group κ hs)
      (MarkedCut.orderedCut_disjoint l.group κ hd) z hz a hA

end WP.V5.Stage1.NonsimpleArea
