import Papers.WP.Proof.Local.GenuineCutModuli.ActualEulerPartition

/-! Each jointly matched piece carries the original marked vertex Euler number. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}

open WP.V5.CompetingCuts

variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
open WP.Critical.ShortConfiguration

open RefinedComponent
open private relativeEdgesInOrder from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.GenuineChildCut WP.V5.Local.WordMinimum WP.V5.Local.Statements
open scoped UpperHalfPlane MatrixGroups

variable {B0 : SourceBundle A AC.complete_domain} {st : Stable g (n - k)}
    (S : ClassicalWPTypeSource B0 g (n - k) st)
    (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin (n - k) → ℝ} (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)

set_option maxHeartbeats 1700000 in
-- The central cut need not be connected. The same vertex numbering is used for every edge.
theorem marked_joint_all_euler
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ))
      (q : PSL2), (∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (BorderedWP.markedImage ρ).val.group),
        Q.point (C.point ⟨projection (BorderedWP.markedImage ρ) x, ⟨x, hx, rfl⟩⟩) =
          (A.model g n p.1).surface.project (q • x)) →
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∀ (d : T.Orbit g (n - k) r),
        markedOrderedDescriptor S l (T.cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
      ∀ (t : T.Orbit g n (k + r)) (ht : T.orbitMem t p.1 (Fin.append p.2.val (proj β))),
        let J := Cuts.cut t p.1 (Fin.append p.2.val (proj β)) ht
        ∃ (Z : (Fin (T.cut d).components ⊕ {i // i ≠ c}) ≃ Fin (T.cut t).components)
          (flip : Fin r → Bool),
          (∀ i, let K := J.piece (Z (.inl i))
            realizedEuler (A.model g n p.1).surface (K.point '' intrinsicInterior K.model)
              (orderedVertexEuler (T.cut d) i)) ∧
          (∀ i j, Z (.inl ((T.cut d).edgeVertex (i,j))) =
            (T.cut t).edgeVertex (Fin.natAdd k i,if flip i then j.rev else j)) ∧
          (∀ i : {i // i ≠ c}, (E.piece i.val).point '' intrinsicInterior (E.piece i.val).model =
            (J.piece (Z (.inr i))).point '' intrinsicInterior (J.piece (Z (.inr i))).model) ∧
          ∀ j, ∃ v : CutTree.Vertex (BorderedWP.markedImage ρ)
              (fun i => C.markedAxisEquiv.symm (Q.model.curves.representative (β i))),
            CutTree.componentAction (BorderedWP.markedImage ρ)
              (fun i => C.markedAxisEquiv.symm (Q.model.curves.representative (β i)))
              (markedReferenceDeckEquiv ρ (S.referencePeripheral.generator j)) v = v ∧
            (J.piece (Z (.inl ((T.cut d).cuspVertex j)))).point ''
                intrinsicInterior (J.piece (Z (.inl ((T.cut d).cuspVertex j)))).model =
              gluedChamberImage ρ Q C β q v := by
  intro E c Q proj C q hp β hi hs hd d hm t ht J
  obtain ⟨U,hχ,ho,hc,hdis,hcover,hcusp,hwall⟩ := actual_euler_piece_partition S l ρ Q C β hi hs hd
    (AC.complete_domain g n p.1) q hp (T.cut d) hm
  obtain ⟨Z,hZ,hleaf⟩ :=
    marked_joint_vertex_images E c β hi U ho hc hdis hcover t ht J
  have hedge (i : Fin r) : ∃ f : Bool, ∀ j, Z (.inl ((T.cut d).edgeVertex (i,j))) =
      (T.cut t).edgeVertex (Fin.natAdd k i,if f then j.rev else j) := by
    obtain ⟨v,hne,hv⟩ := hwall i
    let e j := (T.cut d).edgeVertex (i,j)
    have h := marked_contact_readout ρ Q C β hi hs hd q hp (AC.complete_domain g n p.1)
      U hdis hcover i e v hne hv
    exact joint_edge_pairing AC Cuts E c β hi U i e h t ht Z hZ hleaf
  choose flip hf using hedge
  refine ⟨Z,flip,?_,hf,hleaf,?_⟩
  · intro i K
    have he := hχ i
    rw [hZ] at he
    exact he
  intro j
  obtain ⟨v,hfix,hv⟩ := hcusp j
  exact ⟨v,hfix,(hZ _).symm.trans hv⟩

end WP.V5.Stage1.LiteralCutTransplant
