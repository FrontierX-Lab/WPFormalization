import Papers.WP.Proof.Local.TupleIntegral.FrameConfiguration
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource

/-! Exact original WP sampling and same-frame primitive configurations.
The only additional specification concerns Borel measurability of these FIXED
formulas. It contains no selectable kernel, moment identity, bound or limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking

/-- Same actual physical-area/angle-normalized frame measure, pushed through
the literal primitive configuration read on the genuine frame quotient. -/
def surfaceConfigurationLaw (Gamma : CofiniteSurfaceGroup) (R : ℝ) : Measure (Configuration PSL2) :=
  (normalizedFrameMeasure Gamma.val).map (frameConfiguration Gamma.val R)

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} Ppsi}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- Normal Borel-family proof obligations for the already fixed actual
frame/configuration formulas. No instance is constructed here. -/
structure PrimitiveSamplingMeasurability (B : SourceBundle A hcomplete) : Prop where
  frame : ∀ (Gamma : SurfaceGroup) (R : ℝ), Measurable (frameConfiguration Gamma R)
  family : ∀ g n (hs : WP.Stable g n) (R : ℝ),
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R)

/-- Existing original WP probability, then the SAME source quotient's
actual area/frame rooting, then actual primitive-window configuration. -/
def wpConfigurationLaw (B : SourceBundle A hcomplete) (g n : ℕ)
    (hs : WP.Stable g n) (R : ℝ) : Measure (Configuration PSL2) :=
  (wpProbability G g n).bind
    (fun X => surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R)

def prelimitFactorialMeasure (B : SourceBundle A hcomplete) (g n : ℕ)
    (hs : WP.Stable g n) (R : ℝ) (j : ℕ) : Measure (Fin j → PSL2) :=
  expectedFactorialMeasure (wpConfigurationLaw B g n hs R) j

theorem surfaceConfigurationLaw_isProbability (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (Gamma : CofiniteSurfaceGroup) (R : ℝ) :
    IsProbabilityMeasure (surfaceConfigurationLaw Gamma R) := by
  let := normalizedFrameMeasure_isProbability Gamma
  constructor
  rw [surfaceConfigurationLaw, Measure.map_apply (S.frame Gamma.val R) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem wpConfigurationLaw_isProbability (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (g n : ℕ) (hs : WP.Stable g n) (R : ℝ)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (wpConfigurationLaw B g n hs R) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  constructor
  rw [wpConfigurationLaw, Measure.bind_apply MeasurableSet.univ (S.family g n hs R).aemeasurable]
  have he : ∀ X : G.Moduli g n (fun _ => 0),
      surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R univ = 1 := by
    intro X
    exact (surfaceConfigurationLaw_isProbability B S _ R).measure_univ
  simp only [he, lintegral_const, measure_univ, mul_one]

end WP.V5.Local.TupleIntegral
