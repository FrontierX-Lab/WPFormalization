import Papers.WP.Proof.Local.GenuineCutModuli.ActualAllPositiveLabels

/-! Simultaneous matching on the given fixed WP fiber, including repeated lengths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)

open WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation

set_option maxHeartbeats 1800000 in
-- The representation is chosen once per WP point, before the rank and ordered tuple.
theorem fixed_wp_ordered_edges_and_cuffs (RG : MulticurveRestrictionGeometry G H T)
    (s : PositiveOldLengths k)
    (Y : G.Moduli g (n - k) (markedComplementLengths hn s)) (p : FixedBorderPantsPoint o)
    (h : ReadsFixedWPComplement AC Cuts W0 D o hg hn s Y p) :
  let hs : Stable g (n - k) := by unfold Stable; omega
  let S := W0.typeData g (n - k) hs
  let L := markedComplementLengths hn s
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
  let E := Cuts.cut o.val p.1 p.2.val p.2.property
  let Q := E.piece c
  let hr : k ≤ n - k := by omega
  ∃ (ρ : WP.V5.Local.BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (C : CoreCoordinateRealization Q.model.surface (WP.V5.Local.BorderedWP.markedImage ρ))
    (q : PSL2),
    (D.typeSource g (n - k) hs).toOriginal L
      (activeBoundaryLengths_nonneg hr s.val (fun i => (s.property i).le))
      (WP.V5.Local.BorderedWP.toModuli ρ) = Y ∧
    (∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (BorderedWP.markedImage ρ).val.group),
      Q.point (C.point ⟨projection (BorderedWP.markedImage ρ) x, ⟨x, hx, rfl⟩⟩) =
        (A.model g n p.1).surface.project (q • x)) ∧
    ∀ (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
      (r : ℕ),
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∀ a d : T.Orbit g (n - k) r,
        fixedBorderOrbitMember AC Cuts o hn p a (proj β) →
        markedOrderedDescriptor S l (T.cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
        ∃ (V : Fin (T.cut a).components ≃ Fin (T.cut d).components) (flip : Fin r → Bool),
          (∀ i j, V ((T.cut a).edgeVertex (i,j)) =
            (T.cut d).edgeVertex (i,if flip i then j.rev else j)) ∧
          ∀ i : Fin k, V ((T.cut a).cuspVertex (Fin.castLE (by omega : k ≤ n-k) i)) =
            (T.cut d).cuspVertex (Fin.castLE (by omega : k ≤ n-k) i) := by
  intro hs S L c E Q hr
  obtain ⟨ρ,C,q,hY,_,hp,hold,_,_⟩ :=
    (reads_fixed_complement_all_labels_iff AC Cuts W0 D o hg hn s Y p).mp h
  refine ⟨ρ,C,q,hY,hp,?_⟩
  intro l _ _ r proj
  have hpos (i : Fin k) : 0 < L (Fin.castLE hr i) := by
    change 0 < activeBoundaryLengths hr s.val (Fin.castLE hr i)
    rw [activeBoundaryLengths_apply]
    exact s.property i
  exact all_ordered_edges_and_cuffs AC Cuts o hn S l ρ RG p C q hp hpos hold

end WP.V5.Stage1.LiteralCutTransplant
