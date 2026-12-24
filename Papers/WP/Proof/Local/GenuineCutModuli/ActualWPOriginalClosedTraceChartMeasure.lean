import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPSignedTwistContractionVolumeDensity
import Papers.WP.Proof.Local.WeilPetersson.ActualFNLiouvilleForm
import Mathlib.MeasureTheory.Measure.WithDensity

/-! In the actual closed Fenchel–Nielsen chart, the twist contractions
identify the local volume measure even before length-length entries are computed. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Matrix MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.Representation
open scoped ENNReal

variable (g : ℕ)

local notation "I" => Fin (pantsDimension g 0)
local notation "V" => FNCoordinateSpace g 0
local notation "X" => PositiveFNDomain g 0

private def actualWPClosedCoordinateUnit : I ⊕ I → V
  | .inl i => (Pi.single i 1, 0)
  | .inr i => (0, Pi.single i 1)

/-- Matrix in the original physical length and twist unit vectors. -/
def actualWPClosedTraceChartMatrix (ω : LinearMap.BilinForm ℝ V) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.of fun i j => ω (actualWPClosedCoordinateUnit g i) (actualWPClosedCoordinateUnit g j)

/-- Its symplectic density relative to the original chart's Lebesgue measure. -/
def actualWPClosedTraceChartMeasure (ω : X → LinearMap.BilinForm ℝ V) : Measure X :=
  (positiveCoordinateMeasure g 0).withDensity fun p =>
    ENNReal.ofReal (Real.sqrt (actualWPClosedTraceChartMatrix g (ω p)).det)

private theorem actualWPClosedTraceChartMatrix_twistSides (ω : LinearMap.BilinForm ℝ V) (s : I → ℝ)
    (hSwap : ∀ v w : V, ω v w = -ω w v)
    (hTwist : ∀ (v : V) (i : I), ω v (0, Pi.single i 1) = s i * v.1 i) :
    let Q := actualWPClosedTraceChartMatrix g ω
    Q = fromBlocks Q.toBlocks₁₁ (diagonal s) (-diagonal s) 0 := by
  let Q := actualWPClosedTraceChartMatrix g ω
  have h₁₂ : Q.toBlocks₁₂ = diagonal s := by
    ext i j
    change ω (Pi.single i 1, 0) (0, Pi.single j 1) = _
    by_cases h : i = j
    · subst j
      simp [hTwist]
    · simp [hTwist, h, Ne.symm h]
  have h₂₁ : Q.toBlocks₂₁ = -diagonal s := by
    ext i j
    change ω (0, Pi.single i 1) (Pi.single j 1, 0) = _
    rw [hSwap, hTwist, Matrix.neg_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have h₂₂ : Q.toBlocks₂₂ = 0 := by
    ext i j
    change ω (0, Pi.single i 1) (0, Pi.single j 1) = 0
    rw [hTwist]
    change s j * 0 = 0
    exact mul_zero _
  calc
    Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ Q.toBlocks₂₂ :=
      (fromBlocks_toBlocks Q).symm
    _ = fromBlocks Q.toBlocks₁₁ (diagonal s) (-diagonal s) 0 := by rw [h₁₂, h₂₁, h₂₂]

/-- Oriented twists give the original FN measure when each unit contraction
is its length differential with a sign of magnitude one. -/
theorem actualWPClosedTraceChartMeasure_eq_original_of_signedTwists
    (ω : X → LinearMap.BilinForm ℝ V) (s : X → I → ℝ)
    (hSwap : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ v w : V, ω p v w = -ω p w v)
    (hSigns : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i, s p i * s p i = 1)
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0,
      ∀ (v : V) (i : I), ω p v (0, Pi.single i 1) = s p i * v.1 i) :
    actualWPClosedTraceChartMeasure g ω = fnLocalLiouvilleMeasure g 0 := by
  calc
    actualWPClosedTraceChartMeasure g ω = (positiveCoordinateMeasure g 0).withDensity 1 := by
      apply withDensity_congr_ae
      filter_upwards [hSwap, hSigns, hTwist] with p hp hs hq
      have hFrame := actualWPClosedTraceChartMatrix_twistSides g (ω p) (s p) hp hq
      change ENNReal.ofReal (Real.sqrt (actualWPClosedTraceChartMatrix g (ω p)).det) = 1
      rw [hFrame, actualWPSignedTwistContractionVolumeDensity _ _ hs, ENNReal.ofReal_one]
    _ = fnLocalLiouvilleMeasure g 0 := by
      rw [fnLocalLiouvilleMeasure_eq_positiveCoordinateMeasure, withDensity_one]

/-- Actual unit twist-length contractions on the original chart recover
the same original FN Liouville measure. -/
theorem actualWPClosedTraceChartMeasure_eq_original (ω : X → LinearMap.BilinForm ℝ V)
    (hSwap : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ v w : V, ω p v w = -ω p w v)
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0,
      ∀ (v : V) (i : I), ω p v (0, Pi.single i 1) = v.1 i) :
    actualWPClosedTraceChartMeasure g ω = fnLocalLiouvilleMeasure g 0 := by
  refine actualWPClosedTraceChartMeasure_eq_original_of_signedTwists g ω (fun _ _ => 1)
    hSwap (Filter.Eventually.of_forall fun _ _ => mul_one 1) ?_
  filter_upwards [hTwist] with p hp v i
  simpa only [one_mul] using hp v i

/-- On the original marked closed moduli space, the density computed in the actual
physical chart pushes forward to the existing marked Fenchel–Nielsen measure. -/
theorem actualWPClosedTraceChartMeasure_map_eq_original_marked
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D) (ω : X → LinearMap.BilinForm ℝ V) (s : X → I → ℝ)
    (hSwap : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ v w : V, ω p v w = -ω p w v)
    (hSigns : ∀ᵐ p ∂positiveCoordinateMeasure g 0, ∀ i, s p i * s p i = 1)
    (hTwist : ∀ᵐ p ∂positiveCoordinateMeasure g 0,
      ∀ (v : V) (i : I), ω p v (0, Pi.single i 1) = s p i * v.1 i) :
    (actualWPClosedTraceChartMeasure g ω).map F.chart.symm = markedFNMeasure F := by
  rw [actualWPClosedTraceChartMeasure_eq_original_of_signedTwists g ω s hSwap hSigns hTwist]
  exact (markedFNMeasure_eq_localLiouvilleMeasure g 0 F).symm

end WP.V5.GenuineChildCut
