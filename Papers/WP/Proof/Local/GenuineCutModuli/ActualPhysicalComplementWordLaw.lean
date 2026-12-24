import Papers.WP.Proof.Local.GenuineCutModuli.ActualRelativeWordCatalogue

/-! The original normalized WP law on the marked complement in (K.11). -/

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
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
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
theorem exists_physical_marked_word_complement_law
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
    let R := S.reference
    let P := S.referencePeripheral
    let Aut := S.markingGroup
    let μ := G.wpMeasure g n L
    let q := (Slices.typeSource g n hg).toOriginal L hL
    ∃ (E : ReferencePants R P g)
      (kept : Fin r ↪ Fin (pantsDimension g n)),
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      ∀ b : ℝ,
        let d := fun i => (E.axis (kept i)).deck
        let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
        let count (Y : G.Moduli g n L) := positiveOrderedWordTest Aut d f (q.symm Y)
        (∀ (Y : G.Moduli g n L) (ρ : BorderedWP.MarkedRepresentation P L),
          q (BorderedWP.toModuli ρ) = Y →
          count Y = ∑' w : MulAction.orbit (MappingClass P Aut)
            (fun i => referenceWordClass (d i)),
              f (fun i => referenceWordLength ρ (w.val i))) ∧
        Measurable count ∧
        (∫⁻ Y, count Y ∂(μ univ)⁻¹ • μ) = conditionalComplementOrbitIntegral T o hk s b := by
  classical
  let L := activeBoundaryLengths hk s
  have hL := activeBoundaryLengths_nonneg hk s hs
  let N := Slices.typeSource g n hg
  let q := N.toOriginal L hL
  let B := N.family.action L hL
  let S := W₀.typeData g n hg
  let P := S.referencePeripheral
  let A := S.markingGroup
  obtain ⟨E, C, kept, σ, _, hRight, hCut, hTest⟩ :=
    exists_original_normalized_complement_orbit_law W₀ Slices T o hg hn e₀ hk s hs l
  refine ⟨E, kept, hCut, fun b => ?_⟩
  let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
  let d := fun i => (E.axis (kept i)).deck
  let count (Y : G.Moduli g n L) := positiveOrderedWordTest A d f (q.symm Y)
  refine ⟨?_, ?_⟩
  · rintro Y ρ rfl
    change positiveOrderedWordTest A d f (q.symm (q (BorderedWP.toModuli ρ))) = _
    rw [q.symm_apply_apply, positive_ordered_word_readout]
  · have heq : count = fun Y => ∑' c : MappingClass P A ⧸ referenceOrderedTupleStabilizer A d,
        f (fun i => (C.chart (BorderedWP.move P _ B c.out⁻¹ (σ (q.symm Y)))).val.1 (kept i)) := by
      funext Y
      exact (congrArg (positiveOrderedWordTest A d f) (hRight (q.symm Y)).symm).trans
        (positive_ordered_coset_readout A C B kept f (σ (q.symm Y)))
    let μ := G.wpMeasure g n L
    change Measurable count ∧ (∫⁻ Y, count Y ∂(μ univ)⁻¹ • μ) =
      conditionalComplementOrbitIntegral T o hk s b
    rw [heq]
    exact hTest b

end WP.V5.GenuineChildCut
