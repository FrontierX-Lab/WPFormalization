import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPOriginalClosedTraceChartMeasure
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPolygonTraceBilinear

/-! The original marked FN measure computed from the actual ordered polygon
trace when true unit cuff twists give the signed length pairings. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.WPSource
open scoped MatrixGroups

variable (g : ℕ)

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "S₂" => SL(2, ℝ)
local notation "I" => Fin (pantsDimension g 0)
local notation "V" => FNCoordinateSpace g 0
local notation "X" => PositiveFNDomain g 0

/-- The density of the actual polygon trace on ordered marked letter readouts. -/
def actualWPClosedPolygonTraceVolume (J : X → List (S₂ × (V →ₗ[ℝ] M₂))) : Measure X :=
  actualWPClosedTraceChartMeasure g (fun p => actualWPPolygonTraceBilinear (J p))

/-- Changing the determinant-one lift signs of the same ordered projective
letters leaves the original trace measure unchanged. -/
theorem actualWPClosedPolygonTraceVolume_eq_of_signed_lifts
    (J K : X → List (S₂ × (V →ₗ[ℝ] M₂)))
    (h : ∀ p, List.Forall₂ (fun a b => (a.1 = b.1 ∨ a.1 = -b.1) ∧ a.2 = b.2) (J p) (K p)) :
    actualWPClosedPolygonTraceVolume g J = actualWPClosedPolygonTraceVolume g K := by
  have hForms : (fun p => actualWPPolygonTraceBilinear (J p)) =
      fun p => actualWPPolygonTraceBilinear (K p) :=
    funext fun p => actualWPPolygonTraceBilinear_eq_of_signed_lifts (h p)
  unfold actualWPClosedPolygonTraceVolume
  rw [hForms]

private theorem actualWPClosedPolygonTraceVolume_eq_localLiouville
    (J : X → List (S₂ × (V →ₗ[ℝ] M₂))) (s : X → I → ℝ)
    (hSigns : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i, s p i * s p i = 1)
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ (v : V) (i : I),
      actualWPPolygonTraceForm ((J p).map fun a => (a.1, a.2 v, a.2 (0, Pi.single i 1))) =
        s p i * v.1 i) : actualWPClosedPolygonTraceVolume g J = fnLocalLiouvilleMeasure g 0 := by
  apply actualWPClosedTraceChartMeasure_eq_original_of_signedTwists g
    (fun p => actualWPPolygonTraceBilinear (J p)) s
    (Filter.Eventually.of_forall fun p v w => actualWPPolygonTraceBilinear_swap (J p) v w) hSigns
  filter_upwards [hTwist] with p hp v i
  simpa only [actualWPPolygonTraceBilinear_apply] using hp v i

/-- The orientation sign can be read from the true polygon pairing with
its own unit length vector. The density follows from the two possible
signed contraction identities, without requiring a chosen sign function. -/
theorem actualWPClosedPolygonTraceVolume_eq_local_of_cuff_orientations
    (J : X → List (S₂ × (V →ₗ[ℝ] M₂)))
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i : I,
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ v : V,
        actualWPPolygonTraceBilinear (J p) v (0, Pi.single i 1) = ε * v.1 i) :
    actualWPClosedPolygonTraceVolume g J = fnLocalLiouvilleMeasure g 0 := by
  let s (p : X) (i : I) :=
    actualWPPolygonTraceBilinear (J p) (Pi.single i 1, 0) (0, Pi.single i 1)
  have hCases : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i : I,
      s p i * s p i = 1 ∧ ∀ v : V,
        actualWPPolygonTraceBilinear (J p) v (0, Pi.single i 1) = s p i * v.1 i := by
    filter_upwards [hTwist] with p hp i
    obtain ⟨ε, hε, hPair⟩ := hp i
    have hSign : s p i = ε := by
      simpa only [s, Pi.single_eq_same, mul_one] using hPair (Pi.single i 1, 0)
    rw [hSign]
    refine ⟨?_, hPair⟩
    rcases hε with rfl | rfl <;> norm_num
  apply actualWPClosedPolygonTraceVolume_eq_localLiouville g J s
    (hCases.mono fun _ h i => (h i).1)
  filter_upwards [hCases] with p hp v i
  exact (actualWPPolygonTraceBilinear_apply (J p) v (0, Pi.single i 1)).symm.trans ((hp i).2 v)

/-- Once the actual marked letter derivatives give the signed length
contractions, their polygon trace volume is the original marked FN measure. -/
theorem actualWPClosedPolygonTraceVolume_eq_original_marked
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (J : X → List (S₂ × (V →ₗ[ℝ] M₂))) (s : X → I → ℝ)
    (hSigns : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i, s p i * s p i = 1)
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ (v : V) (i : I),
      actualWPPolygonTraceForm ((J p).map fun a => (a.1, a.2 v, a.2 (0, Pi.single i 1))) =
        s p i * v.1 i) :
    (actualWPClosedPolygonTraceVolume g J).map F.chart.symm = markedFNMeasure F := by
  rw [actualWPClosedPolygonTraceVolume_eq_localLiouville g J s hSigns hTwist]
  exact (markedFNMeasure_eq_localLiouvilleMeasure g 0 F).symm

/-- The same polygon trace gives the marked measure of the project's mixed-end
family at its genuine zero-end slice. -/
theorem actualWPClosedPolygonTraceVolume_eq_original_borderedMarked
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0} {D : ReferencePants R P g}
    {L : Fin 0 → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
    (J : X → List (S₂ × (V →ₗ[ℝ] M₂))) (s : X → I → ℝ)
    (hSigns : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i, s p i * s p i = 1)
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ (v : V) (i : I),
      actualWPPolygonTraceForm ((J p).map fun a => (a.1, a.2 v, a.2 (0, Pi.single i 1))) =
        s p i * v.1 i) :
    (actualWPClosedPolygonTraceVolume g J).map F.chart.symm = BorderedWP.markedFNMeasure F := by
  rw [actualWPClosedPolygonTraceVolume_eq_localLiouville g J s hSigns hTwist]
  exact (borderedMarkedFNMeasure_eq_localLiouvilleMeasure g 0 F).symm

/-- The signed readout of each actual cuff determines the original closed
ordinary marked measure without additional orientation data. -/
theorem actualWPClosedPolygonTraceVolume_eq_original_marked_of_cuff_orientations
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (J : X → List (S₂ × (V →ₗ[ℝ] M₂)))
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i : I,
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ v : V,
        actualWPPolygonTraceBilinear (J p) v (0, Pi.single i 1) = ε * v.1 i) :
    (actualWPClosedPolygonTraceVolume g J).map F.chart.symm = markedFNMeasure F := by
  rw [actualWPClosedPolygonTraceVolume_eq_local_of_cuff_orientations g J hTwist]
  exact (markedFNMeasure_eq_localLiouvilleMeasure g 0 F).symm

/-- The signed readout on the zero-end slice determines the original
mixed-end marked measure with the same intrinsic trace density. -/
theorem actualWPClosedPolygonTraceVolume_eq_original_borderedMarked_of_cuff_orientations
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0} {D : ReferencePants R P g}
    {L : Fin 0 → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
    (J : X → List (S₂ × (V →ₗ[ℝ] M₂)))
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i : I,
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ v : V,
        actualWPPolygonTraceBilinear (J p) v (0, Pi.single i 1) = ε * v.1 i) :
    (actualWPClosedPolygonTraceVolume g J).map F.chart.symm = BorderedWP.markedFNMeasure F := by
  rw [actualWPClosedPolygonTraceVolume_eq_local_of_cuff_orientations g J hTwist]
  exact (borderedMarkedFNMeasure_eq_localLiouvilleMeasure g 0 F).symm

end WP.V5.GenuineChildCut
