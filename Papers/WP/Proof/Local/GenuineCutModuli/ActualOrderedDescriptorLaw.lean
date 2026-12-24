import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedDescriptorCount
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPhysicalComplementWordLaw

/-! The normalized WP integral for each prescribed ordered cut descriptor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.CoreCover
open WP.External.ShortFillingGeometry
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open WP.RandomGeometry WP.V5.Critical.DisjointPants WP.V5.DenseGeometry.LengthSimplex
universe u v w z

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem exists_physical_ordered_descriptor_law
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    (T : MulticurveTopology.{u, v, w, z} G H)
    {g n r k : ℕ} (o : T.Orbit g n r) (hg : Stable g n) (hn : 1 ≤ n) (e₀ : Fin r)
    (hk : k ≤ n) (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    let D := T.cut o
    let L := activeBoundaryLengths hk s
    let hL := activeBoundaryLengths_nonneg hk s hs
    let S := W₀.typeData g n hg
    let P := S.referencePeripheral
    let μ := G.wpMeasure g n L
    let q := (Slices.typeSource g n hg).toOriginal L hL
    ∀ b : ℝ, ∃ count : G.Moduli g n L → ℝ≥0∞,
      Measurable count ∧
      (∫⁻ Y, count Y ∂(μ univ)⁻¹ • μ) = conditionalComplementOrbitIntegral T o hk s b ∧
      ∀ (Y : G.Moduli g n L) (ρ : BorderedWP.MarkedRepresentation P L),
        q (BorderedWP.toModuli ρ) = Y →
        ∀ (m : SL2Lift (Deck (BorderedWP.markedImage ρ)))
          [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
          (B : BorderedGeometry.{u, v})
          (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ)),
        count Y = (Nat.card {β : {γ : Fin r → B.curves.Primitive //
          (∀ i, B.curves.trace (γ i) ⊆ intrinsicInterior B) ∧
          markedOrderedDescriptor S l D
            (fun i => referenceWordClass (primitiveReferenceWord ρ C (γ i)))} //
            (∑ i, B.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  classical
  intro D L hL S P μ q b
  obtain ⟨E, kept, ⟨I⟩, h⟩ :=
    exists_physical_marked_word_complement_law W₀ Slices T o hg hn e₀ hk s hs l
  let a := fun i => E.axis (kept i)
  have ha : IsSimpleCut S.reference.val a :=
    ⟨fun i => E.simple (kept i),
      fun i j hne => E.disjoint (kept i) (kept j) (kept.injective.ne hne)⟩
  have J : (orderedReferenceDescriptor S l a ha).Isomorphism D := I
  let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
  let count (Y : G.Moduli g n L) :=
    positiveOrderedWordTest S.markingGroup (fun i => (a i).deck) f (q.symm Y)
  refine ⟨count, (h b).2.1, (h b).2.2, ?_⟩
  rintro Y ρ rfl m _ _ B C
  unfold count
  rw [q.symm_apply_apply]
  exact actual_ordered_descriptor_simplex_card W₀ S L ρ l m
    ((Slices.typeSource g n hg).family.action L hL) a ha C D J b

end WP.V5.GenuineChildCut
