import Papers.WP.Proof.Local.GenuineCutModuli.ActualConditionalSimplexLaw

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
theorem exists_original_normalized_complement_orbit_law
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
    let B := (Slices.typeSource g n hg).family.action L hL
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (σ : BorderedWP.Moduli P L → BorderedWP.MarkedClass P L),
      Measurable σ ∧ Function.RightInverse σ (BorderedWP.forgetMarking P L) ∧
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      ∀ b : ℝ,
        let J := referenceOrderedTupleStabilizer Aut (fun i => (E.axis (kept i)).deck)
        let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
        let count (Y : G.Moduli g n L) :=
          ∑' c : MappingClass P Aut ⧸ J, f (fun i =>
            (C.chart (BorderedWP.move P _ B c.out⁻¹ (σ (q.symm Y)))).val.1 (kept i))
        Measurable count ∧
        (∫⁻ Y, count Y ∂(μ univ)⁻¹ • μ) = conditionalComplementOrbitIntegral T o hk s b := by
  classical
  let L := activeBoundaryLengths hk s
  have hL := activeBoundaryLengths_nonneg hk s hs
  let μ := G.wpMeasure g n L
  let N := Slices.typeSource g n hg
  let q := N.toOriginal L hL
  let ν := N.family.measure L hL
  let B := N.family.action L hL
  let S := W₀.typeData g n hg
  let P := S.referencePeripheral
  let A := S.markingGroup
  obtain ⟨E, C, kept, σ, hσ, hRight, hCut, hTest⟩ :=
    exists_ordered_conditional_simplex_law W₀ Slices T o hg hn e₀ hk s hs l
  refine ⟨E, C, kept, σ, hσ, hRight, hCut, fun b => ?_⟩
  let J := referenceOrderedTupleStabilizer A (fun i => (E.axis (kept i)).deck)
  let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
  let readout (z : BorderedWP.Moduli P L) (c : MappingClass P A ⧸ J) :=
    f (fun i => (C.chart (BorderedWP.move P _ B c.out⁻¹ (σ z))).val.1 (kept i))
  let U (z : BorderedWP.Moduli P L) := ∑' c, readout z c
  let V := ENNReal.ofReal (wpVolume G g n L)
  have hV : V = μ univ := ENNReal.ofReal_toReal (G.finite_volume g n L hg hL)
  have hV₀ := actual_cusp_volume_positive Ψ G g n hg hn
  have hp : 0 < wpVolume G g n L := hV₀.trans_le (by
    simpa only [one_mul] using (le_div_iff₀ hV₀).mp
      (geometric_boundary_majorant_nonempty Ψ G g n hg hn L hL).1)
  have hnz : V ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hfinite : V ≠ ⊤ := ENNReal.ofReal_ne_top
  let test (z : BorderedWP.Moduli P L) := ∑' c, readout z c / V
  have hscale (z) : test z = V⁻¹ * U z := by
    unfold test U
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun c => by rw [div_eq_mul_inv, mul_comm]
  have h := hTest b
  change Measurable test ∧ (∫⁻ z, test z ∂ν) = _ at h
  have hm : Measurable U := by
    have he : U = fun z => V * test z := by
      funext z
      rw [hscale, ← mul_assoc, ENNReal.mul_inv_cancel hnz hfinite, one_mul]
    rw [he]
    exact measurable_const.mul h.1
  have hq : MeasurePreserving q.symm μ ν := (N.measure_preserving L hL).symm q
  change Measurable (U ∘ q.symm) ∧ (∫⁻ Y, U (q.symm Y) ∂(μ univ)⁻¹ • μ) = _
  refine ⟨hm.comp q.symm.measurable, ?_⟩
  rw [lintegral_smul_measure, hq.lintegral_comp hm, ← hV, ← h.2]
  simp_rw [hscale]
  exact (lintegral_const_mul _ hm).symm

end WP.V5.GenuineChildCut
