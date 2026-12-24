import Papers.WP.Proof.Local.ParabolicMean.Source
import Papers.WP.Proof.Local.SamplingFamily.Source
import Papers.WP.Proof.Local.FrameHaar.Geometry
import Papers.WP.Proof.Local.TupleIntegral.SourceWindowIdentity

/-! The complete original prelimit formula (W.5), with both original sampling
measurability fields and the fixed frame geometry supplied by their actual
constructions. The unchanged normal SourceBundle and classical WP source
remain explicit; no carrier expansion or limiting law is claimed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} Ppsi}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The full bounded Borel window-test formula, for every factorial order,
including zero, on the same source WP measure and actual quotient frames. -/
theorem source_prelimit_window_identity (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) (j : ℕ)
    (f : WindowTuple R j → ℝ) (hf : Measurable f)
    (hbounded : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C) :
    prelimitWindowIntegral B g n hs R j f =
      (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)))⁻¹ *
        ∫ X : G.Moduli g n (fun _ => 0),
          ∫ fr : FrameBundle (B.group g n hs X),
            ∑ t : OrderedTuple (frameConfiguration (B.group g n hs X) R fr).atoms j,
              f (orderedTupleInWindow (B.group g n hs X) R fr j t)
            ∂frameMeasure (B.group g n hs X)
          ∂wpProbability G g n := by
  exact prelimit_window_identity B W FrameHaar.fixedFrameHaarGeometry
    (SamplingFamily.primitiveSamplingMeasurability B) g n hs R hR hpos j f hf hbounded

/-- The original W.5 formula holds for every stable type, including
closed types and factorial order zero. The normalization mass is
obtained from the original WP volume law. -/
theorem actual_wp_prelimit_window_identity (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R)
    (j : ℕ)
    (f : WindowTuple R j → ℝ) (hf : Measurable f)
    (hbounded : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C) :
    prelimitWindowIntegral B g n hs R j f =
      (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)))⁻¹ *
        ∫ X : G.Moduli g n (fun _ => 0),
          ∫ fr : FrameBundle (B.group g n hs X),
            ∑ t : OrderedTuple (frameConfiguration (B.group g n hs X) R fr).atoms j,
              f (orderedTupleInWindow (B.group g n hs X) R fr j t)
            ∂frameMeasure (B.group g n hs X)
          ∂wpProbability G g n := by
  let _ := WP.V5.Local.ParabolicMean.source_wp_probability (G := G) g n hs
  have hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0 := by
    intro hz
    have hzero : wpProbability G g n univ = 0 := by
      simp only [wpProbability,Measure.smul_apply,smul_eq_mul,hz,mul_zero]
    exact zero_ne_one (hzero.symm.trans measure_univ)
  exact source_prelimit_window_identity B W g n hs R hR hpos j f hf hbounded

end WP.V5.Local.TupleIntegral
