import Papers.WP.Proof.Local.GenuineCutModuli.ActualJointLoopTransport

/-! Simultaneous labelled incidence on the actual canonical WP gluing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections

open WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

set_option maxHeartbeats 2400000 in
-- The representation is chosen once per WP point, before the rank and ordered tuple.
theorem canonical_wp_ordered_edges_and_ends
    {g n k : ℕ} (D : ClassicalBorderedSlices (W₀))
    (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
    (RG : MulticurveRestrictionGeometry (G₀) (H) (T₀))
    (s : PositiveOldLengths k)
    (Y : (G₀).Moduli g (n - k) (markedComplementLengths hn s)) (p : FixedBorderPantsPoint o)
    (h : ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y p) :
  let hs : Stable g (n - k) := by unfold Stable; omega
  let S := (W₀).typeData g (n - k) hs
  let L := markedComplementLengths hn s
  let c := (pantsOrbitLabelIso (T₀) o).vertexEquiv (0 : Fin (k + 1))
  let E := (J₀).cut o.val p.1 p.2.val p.2.property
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
        ((A).model g n p.1).surface.project (q • x)) ∧
    ∀ (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
      (r : ℕ),
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      ((A).primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    ∀ (β : Fin r → Q.model.curves.Primitive),
      (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) →
      (∀ i, SimpleTrace Q.model (β i)) →
      Pairwise (fun i j => Disjoint
        (Q.model.curves.trace (β i)) (Q.model.curves.trace (β j))) →
      ∀ a d : (T₀).Orbit g (n - k) r,
        fixedBorderOrbitMember (AC) (J₀) o hn p a (proj β) →
        markedOrderedDescriptor S l ((T₀).cut d)
          (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) →
        ∃ (V : Fin ((T₀).cut a).components ≃ Fin ((T₀).cut d).components) (flip : Fin r → Bool),
          (∀ i j, V (((T₀).cut a).edgeVertex (i,j)) =
            ((T₀).cut d).edgeVertex (i,if flip i then j.rev else j)) ∧
          ∀ i, V (((T₀).cut a).cuspVertex i) = ((T₀).cut d).cuspVertex i := by
  intro hs S L c E Q hr
  obtain ⟨ρ,C,q,hY,_,hp,hold,_,hcusp⟩ :=
    (reads_fixed_complement_all_labels_iff (AC) (J₀) (W₀) D o hg hn s Y p).mp h
  refine ⟨ρ,C,q,hY,hp,?_⟩
  intro l _ _ r proj
  have hpos (i : Fin k) : 0 < L (Fin.castLE hr i) := by
    change 0 < activeBoundaryLengths hr s.val (Fin.castLE hr i)
    rw [activeBoundaryLengths_apply]
    exact s.property i
  let st : Stable g n := by unfold Stable; omega
  let parent := (W₀).typeData g n st
  let γ := fun j => ((parent.sourceCusps p.1).peripheral.generator j : PSL2)
  exact transport_ordered_edges_and_ends (AC) (J₀) o hn S l ρ RG p γ
    (fun t κ ht j x => actual_wp_cusp_vertex_of_loop I hI st t p.1 κ ht j x)
    C q hp hpos hold hcusp

end WP.V5.Stage1.LiteralCutTransplant
