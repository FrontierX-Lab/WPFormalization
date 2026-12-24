import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPOrderedOrbitIdentity

/-! Convert the unique physical and marked ordered orbit into a two-sided membership test. -/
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

set_option maxHeartbeats 2000000 in
-- Membership itself forces simplicity and disjointness on each side.
theorem ordered_full_membership (RG : MulticurveRestrictionGeometry G H T)
    (m : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L S.markingGroup)
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ)),
    (∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∀ a d : T.Orbit g (n - k) r,
        fixedBorderOrbitMember AC Cuts o hn p a (proj β) →
        markedOrderedDescriptor S l (T.cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
        a = d) →
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      ∀ a : T.Orbit g (n - k) r,
        (fixedBorderOrbitMember AC Cuts o hn p a (proj β) ↔
          markedOrderedDescriptor S l (T.cut a)
            (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i)))) := by
  intro E c Q proj C h β hi a
  constructor
  · intro hm
    obtain ⟨hs,hd⟩ := (exists_fixed_border_orbit_iff_interior_simple AC Cuts o hn RG p β hi).mp
      ⟨a,hm⟩
    obtain ⟨d,hd',_⟩ := interior_marked_orbit_exists_unique S l T ρ C β hi hs hd
    exact (h β hi hs hd a d hm hd').symm ▸ hd'
  · intro hm
    obtain ⟨d,hd,he,hI⟩ := hm
    have hword : (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) ∈
        MulAction.orbit (MappingClass S.referencePeripheral S.markingGroup)
          (fun i => referenceWordClass (d i).deck) := by
      rw [funext he]
      exact MulAction.mem_orbit_self _
    obtain ⟨F,hF⟩ := cut_interior_word_equiv S L ρ l m S.markingGroup Act d hd C
    obtain ⟨_,hs,hp'⟩ := hF ⟨β,hi,hword⟩
    obtain ⟨w,hw,_⟩ := (physical_ordered_orbit_unique AC Cuts o hn RG p β hi).mpr
      ⟨fun i => (hs i).1,hp'⟩
    exact (h β hi (fun i => (hs i).1) hp' w a hw ⟨d,hd,he,hI⟩) ▸ hw

set_option maxHeartbeats 2000000 in
-- Compare the constrained tuple sets before taking their finite cardinality.
theorem ordered_direct_count (RG : MulticurveRestrictionGeometry G H T)
    (m : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L S.markingGroup)
    (p : FixedBorderPantsPoint o) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (C : CoreCoordinateRealization Q.model.surface (BorderedWP.markedImage ρ)),
    (∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∀ a d : T.Orbit g (n - k) r,
        fixedBorderOrbitMember AC Cuts o hn p a (proj β) →
        markedOrderedDescriptor S l (T.cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
        a = d) →
    ∀ (a : T.Orbit g (n - k) r), ∀ b : ℝ,
      fixedBorderOrbitSimplexCount AC Cuts o hn p a b =
        (Nat.card {β : {γ : Fin r → Q.model.curves.Primitive //
          (∀ i, Q.model.curves.trace (γ i) ⊆ intrinsicInterior Q.model) ∧
          markedOrderedDescriptor S l (T.cut a)
            (fun i => referenceWordClass (primitiveReferenceWord ρ C (γ i)))} //
            (∑ i, Q.model.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  intro E c Q proj C horbit a b
  have he : (fun γ : Fin r → Q.model.curves.Primitive =>
      (∀ i, Q.model.curves.trace (γ i) ⊆ intrinsicInterior Q.model) ∧
      fixedBorderOrbitMember AC Cuts o hn p a (proj γ)) =
      (fun γ => (∀ i, Q.model.curves.trace (γ i) ⊆ intrinsicInterior Q.model) ∧
      markedOrderedDescriptor S l (T.cut a)
        (fun i => referenceWordClass (primitiveReferenceWord ρ C (γ i)))) := by
    funext γ
    apply propext
    exact and_congr_right fun h =>
      ordered_full_membership AC Cuts o hn S l ρ RG m Act p C horbit γ h a
  rw [← he]
  exact fixed_border_orbit_simplex_interior_card AC Cuts o hn p a b

end WP.V5.Stage1.LiteralCutTransplant
