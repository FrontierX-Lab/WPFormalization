import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedComplementSimplex

/-! The normalized (K.11) kernel as a geometric marked count at fixed boundary data. -/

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

open WP.RandomGeometry WP.V5.Critical.DisjointPants WP.V5.DenseGeometry.LengthSimplex
universe u v w z

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem exists_ordered_conditional_simplex_law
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
    let ν := (Slices.typeSource g n hg).family.measure L hL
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
        let count (z : BorderedWP.Moduli P L) :=
          ∑' c : MappingClass P Aut ⧸ J,
            f (fun i => (C.chart (BorderedWP.move P _ B c.out⁻¹ (σ z))).val.1 (kept i)) /
              ENNReal.ofReal (wpVolume G g n L)
        Measurable count ∧
        (∫⁻ z, count z ∂ν) = conditionalComplementOrbitIntegral T o hk s b := by
  classical
  let L := activeBoundaryLengths hk s
  have hL := activeBoundaryLengths_nonneg hk s hs
  let L' : LengthFace n {i | L i = 0} :=
    ⟨L, fun i => ⟨fun h => h, fun h => lt_of_le_of_ne (hL i) (Ne.symm h)⟩⟩
  obtain ⟨E, C, kept, σ, hσ, hRight, hCut, hOrbit⟩ :=
    exists_positive_ordered_orbit_integral W₀ Slices (T.cut o) (T.cut_stable o) hg e₀
      (T.cut_connected o) (T.cut_euler o) l L'
  refine ⟨E, C, kept, σ, hσ, hRight, hCut, fun b => ?_⟩
  let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (simplex_measurable r b)
  obtain ⟨hm, he⟩ := hOrbit (fun x => f x / ENNReal.ofReal (wpVolume G g n L))
    (hf.div_const _)
  refine ⟨hm, ?_⟩
  rw [positive_face_simplex_kernel T hg hn o hk s hs b]
  have hj : ((T.cut o).orientationStabilizerIndex : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (T.cut o).orientationStabilizerIndex_pos.ne'
  have rearrange (a b c : ℝ≥0∞) : a / b * c = a * c / b := by
    simp only [div_eq_mul_inv]
    exact mul_right_comm _ _ _
  simp only [rearrange] at he
  exact (show _ = T.coefficient o * _ from
    (by rw [MulticurveTopology.coefficient, ← he, ← mul_assoc,
      ENNReal.inv_mul_cancel hj (ENNReal.natCast_ne_top _), one_mul]))

end WP.V5.GenuineChildCut
