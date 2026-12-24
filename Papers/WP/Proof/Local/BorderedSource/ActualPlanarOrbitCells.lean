import Papers.WP.Proof.Local.BorderedSource.ActualPlanarOrbitWindows

/-! Fixed positive-cuff orbital counts in the actual marked FN coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedSource
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.WPSource
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.RandomGeometry (activeBoundaryLengths)
open WP.V5.Stage1.PruningAttachment
open WP.V5.Local.BorderedWP

universe u v w

section
variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} {M : GeometricMarkingGroup P} {Y : ReferencePants R P g}
  {F : ClassicalFNCoordinates Y L} {B : InversePrecompositionAction P L M}
  {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν)

/-- The cell of first appearance in the quotient, pulled back to the original FN cone. -/
def markedFirstCell (i : ℕ) : Set (PositiveFNDomain g n) :=
  let π := forgetMarking P L
  let images := fun j => π '' O.domain j
  F.chart.symm ⁻¹' ((π ⁻¹' disjointed images i) ∩ O.domain i)

/-- Integration with the exact finite stabilizer weights, even on chart overlaps. -/
theorem original_fixed_integral_fn_cells (f : Moduli P L → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) = ∑' i : ℕ,
      (Nat.card (actualStabilizer P L B (O.centre i)) : ℝ≥0∞)⁻¹ *
        ∫⁻ x in markedFirstCell O i, f (forgetMarking P L (F.chart.symm x))
          ∂positiveCoordinateMeasure g n := by
  let π := forgetMarking P L
  let images := fun j => π '' O.domain j
  have hp : Measurable π := measurable_forgetMarking P L
  have hd : ∀ i, MeasurableSet (disjointed images i) :=
    MeasurableSet.disjointed O.image_measurable
  have hc : (⋃ i, disjointed images i) = univ := by
    rw [iUnion_disjointed]
    exact O.cover
  have he := lintegral_iUnion (μ := ν) hd (disjoint_disjointed images) f
  rw [hc, Measure.restrict_univ] at he
  rw [he]
  apply tsum_congr
  intro i
  have hsub : disjointed images i ⊆ images i := disjointed_subset _ _
  have h : ν.restrict (disjointed images i) =
      (ν.restrict (images i)).restrict (disjointed images i) := by
    rw [Measure.restrict_restrict (hd i), inter_eq_left.mpr hsub]
  have hmeas := (hd i).preimage hp
  have hU := (O.domain_open i).measurableSet
  have hν := O.measure_eq i
  change ν.restrict (images i) = _ at hν
  rw [h, hν, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map (hd i) hf hp, Measure.restrict_restrict hmeas,
    BorderedWP.markedFNMeasure, smul_eq_mul]
  have hcomp : Measurable (fun x => f (π x)) := hf.comp hp
  rw [setLIntegral_map (hmeas.inter hU) hcomp F.chart.symm.continuous.measurable]
  rfl

end


variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc}
  {a l : ℕ} {hs : WP.Stable 0 (a + l + 1)}
  {S : ClassicalWPTypeSource B₀ 0 (a + l + 1) hs}
  (D : ClassicalBorderedTypeSource S)

/-- The remaining identity compares ordinary FN integrals with the two cut volumes. -/
theorem fixed_planar_orbit_integration_iff_coordinate_counts :
    ClassicalFixedPositivePlanarOrbitIntegration D ↔
    (1 ≤ a → 2 ≤ l →
    ∀ (L : ℝ) (hL : 0 < L) (b : PSLAxis S.reference.val)
      (I : Finset (Fin (a + l))), I.card = l → HasPositivePlanarReferenceSplit (S:=S) L hL b I →
    ∀ q : ℚ,
      let x : Fin 1 → ℝ := fun _ => L
      let L₀ := carrierBoundaryLengths (a + l) x
      let h₀ := carrier_lengths_nonnegative (a + l) x (fun _ => hL)
      let W := referenceOrbitLengthTest (L:=L₀) S.markingGroup b.deck
        (fun t => if t < (q : ℝ) then 1 else 0)
      let O := D.family.charts L₀ h₀
      let F := D.family.coordinates L₀ h₀
      let B := D.family.action L₀ h₀
      (∑' i : ℕ, (Nat.card (actualStabilizer S.referencePeripheral L₀ B (O.centre i)) : ℝ≥0∞)⁻¹ *
        ∫⁻ x in markedFirstCell O i, W (forgetMarking S.referencePeripheral L₀ (F.chart.symm x))
          ∂positiveCoordinateMeasure 0 (a+l+1)) =
        ∫⁻ t in Ioo (0:ℝ) (q : ℝ), ENNReal.ofReal (
          wpVolume G 0 (a + 2) (activeBoundaryLengths (show 2 ≤ a + 2 by omega) ![L, t]) *
          wpVolume G 0 (l + 1) (activeBoundaryLengths (show 1 ≤ l + 1 by omega)
            (fun _ : Fin 1 => t)) * t)) := by
  rw [fixed_planar_orbit_integration_iff_rational_counts D]
  constructor
  · intro h ha hl L hL b I hI hs' q
    have hw := h ha hl L hL b I hI hs' q
    let L₀ := carrierBoundaryLengths (a + l) (fun _ : Fin 1 => L)
    have h₀ : ∀ i, 0 ≤ L₀ i := carrier_lengths_nonnegative (a+l) _ (fun _ => hL)
    exact (original_fixed_integral_fn_cells (D.family.charts L₀ h₀) _
      (referenceOrbitLengthTest_lt_measurable S.markingGroup b.deck (q:ℝ))).symm.trans hw
  · intro h ha hl L hL b I hI hs' q
    let L₀ := carrierBoundaryLengths (a + l) (fun _ : Fin 1 => L)
    have h₀ : ∀ i, 0 ≤ L₀ i := carrier_lengths_nonnegative (a+l) _ (fun _ => hL)
    exact (original_fixed_integral_fn_cells (D.family.charts L₀ h₀) _
      (referenceOrbitLengthTest_lt_measurable S.markingGroup b.deck (q:ℝ))).trans
        (h ha hl L hL b I hI hs' q)

end WP.V5.Local.BorderedSource
