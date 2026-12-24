import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsCentralCard

/-! Compare both original component numbers for a tuple in a single physical gluing. -/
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

set_option maxHeartbeats 1100000 in
-- Compute the same joint component number from the two actual partitions.
theorem physical_marked_component_number (RG : MulticurveRestrictionGeometry G H T)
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
      ∀ a d : T.Orbit g (n - k) r,
        fixedBorderOrbitMember AC Cuts o hn p a (proj β) →
        markedOrderedDescriptor S l (T.cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
        (T.cut a).components = (T.cut d).components := by
  intro E c Q proj C q hp β hi hs hd a d ha hm
  obtain ⟨t,ht,hcard⟩ := actual_joint_member_components AC Cuts o hn RG p (proj β) a ha
  let J := Cuts.cut t p.1 (Fin.append p.2.val (proj β)) ht
  have hh := @actual_marked_piece_partition P G H A AC.complete_domain B0 g (n - k) r st S l
    (by infer_instance) (by infer_instance) L ρ (A.model g n p.1) Q C β hi hs hd
    (AC.complete_domain g n p.1) q hp (T.cut d) hm
  have hh' := hh.choose_spec
  have heq := actual_joint_component_split E c β hi hh.choose hh'.1 hh'.2.1 hh'.2.2.1 hh'.2.2.2.1
  let e := heq.choose
  have he := Fintype.card_congr (J.componentEquiv.symm.trans e)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at he
  exact Nat.add_right_cancel (hcard.symm.trans he)

end WP.V5.Stage1.LiteralCutTransplant
