import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedComponentComparison

/-! Exact orbit membership for all connected cut complements, with arbitrary numbered edges. -/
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

private theorem singleton_cut_euler (d : T.Orbit g n r)
    (h : (T.cut d).components = 1) (v : Fin (T.cut d).components) :
    (T.cut d).genus v + r = g := by
  have he := T.cut_euler d
  have hs : ∑ i, (T.cut d).genus i = (T.cut d).genus v := by
    apply Finset.sum_eq_single v
    · intro i _ hi
      exact False.elim (hi (Fin.ext (by omega)))
    · simp
  rw [hs] at he
  omega

theorem singleton_cut_orbit_eq (a d : T.Orbit g n r)
    (ha : (T.cut a).components = 1) (hd : (T.cut d).components = 1) : a = d := by
  let V := finCongr (ha.trans hd.symm)
  have h (x y : Fin (T.cut d).components) : x = y := Fin.ext (by omega)
  apply T.cut_classifies
  refine ⟨⟨V,fun _ => false,?_,fun _ => h _ _,fun _ _ => h _ _⟩⟩
  intro i
  exact Nat.add_right_cancel ((singleton_cut_euler d hd (V i)).trans
    (singleton_cut_euler a ha i).symm)

set_option maxHeartbeats 1300000 in
-- Compare the two unique labelled orbits at this very tuple.
theorem single_component_original_orbit_iff (RG : MulticurveRestrictionGeometry G H T)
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
      ∀ a : T.Orbit g (n - k) r, (T.cut a).components = 1 →
        (fixedBorderOrbitMember AC Cuts o hn p a (proj β) ↔
          markedOrderedDescriptor S l (T.cut a)
            (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i)))) := by
  intro E c Q proj C q hp β hi hs hd a ha
  have he := physical_marked_component_number AC Cuts o hn S l ρ RG p C q hp β hi hs hd
  constructor
  · intro h
    obtain ⟨d,hm,_⟩ := interior_marked_orbit_exists_unique S l T ρ C β hi hs hd
    have hEq := singleton_cut_orbit_eq a d ha ((he a d h hm).symm.trans ha)
    exact hEq.symm ▸ hm
  · intro hm
    obtain ⟨d,h,_⟩ :=
      (physical_ordered_orbit_unique AC Cuts o hn RG p β hi).mpr ⟨hs,hd⟩
    have hEq := singleton_cut_orbit_eq d a ((he d a h hm).trans ha) ha
    exact hEq ▸ h

end WP.V5.Stage1.LiteralCutTransplant
