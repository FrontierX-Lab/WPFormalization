import Papers.WP.Proof.Local.GenuineCutModuli.ActualJointChamberEuler

/-! One matching gives the old endpoint and each surviving parabolic loop in the same pieces. -/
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
theorem marked_joint_euler_and_ends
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
    (∀ i : Fin k, 0 < L (Fin.castLE (by omega : k ≤ n-k) i)) →
    (∀ i : Fin k, SameBoundaryDeckClass (A.model g n p.1).surface
      ((A.model g n p.1).curves.representative (A.primitiveEquiv g n p.1 (p.2.val i))).deck.val
      (q * ρ.val.hom (S.referencePeripheral.generator (Fin.castLE (by omega : k ≤ n-k) i)) * q⁻¹)) →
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
          (∀ i : Fin k, ∃ j : Fin 2,
            (T.cut t).edgeVertex (retainedOldSlots k r i,j) =
              Z (.inl ((T.cut d).cuspVertex (Fin.castLE (by omega : k ≤ n-k) i)))) ∧
          ∀ (i : Fin (n-k)) (a : DeckIsometry),
            SameBoundaryDeckClass (A.model g n p.1).surface a
              (q * ρ.val.hom (S.referencePeripheral.generator i) * q⁻¹) →
            let K := J.piece (Z (.inl ((T.cut d).cuspVertex i)))
            realizedDeckLoop (A.model g n p.1).surface (K.point '' intrinsicInterior K.model)
              a := by
  intro E c Q proj C q hp hpos hold β hi hs hd d hm t ht J
  obtain ⟨Z,f,hχ,hf,hl,hv⟩ :=
    marked_joint_all_euler AC Cuts o S l ρ p C q hp β hi hs hd d hm t ht
  refine ⟨Z,f,hχ,hf,hl,?_,?_⟩
  swap
  · intro i a ha K
    obtain ⟨v,hfix,he⟩ := hv i
    have h := placed_marker_loop ρ Q C β hi hs hd q i v hfix
    rw [← he] at h
    exact placed_conjugate_loop (AC.complete_domain g n p.1) ha h
  intro i
  let j := Fin.castLE (by omega : k ≤ n-k) i
  obtain ⟨v,hfix,he⟩ := hv j
  let γ := A.primitiveEquiv g n p.1 (p.2.val i)
  let M := A.model g n p.1
  let y := (M.curves.representative γ).axis 0
  have hy : M.surface.project y ∈ M.curves.trace γ := ⟨y,mem_range_self 0,rfl⟩
  have hx := hy
  rw [placed_peripheral_trace q (AC.complete_domain g n p.1) γ _ (hold i)] at hx
  have hb := fixed_peripheral_axis_contact ρ Q C β hi hs hd q (AC.complete_domain g n p.1)
    j (hpos i) v hfix hx
  rw [← he] at hb
  have ha : M.surface.project y ∈ M.curves.trace (A.primitiveEquiv g n p.1
      (Fin.append p.2.val (proj β) (retainedOldSlots k r i))) := by
    rw [show Fin.append p.2.val (proj β) (retainedOldSlots k r i) = p.2.val i from
      Fin.append_left _ _ _]
    exact hy
  exact (joint_cut_contact_readout AC Cuts t _ _ ht _ ha _).mp hb

end WP.V5.Stage1.LiteralCutTransplant
