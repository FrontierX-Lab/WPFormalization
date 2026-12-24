import Papers.WP.Proof.Local.TupleIntegral.WindowSupport
import Papers.WP.Proof.Local.TupleIntegral.FrameHaarCoordinates

/-! Source-level appT (W.5), with its full arbitrary bounded Borel K_R^j
test domain. This is only the exact prelimit definition/expectation bridge,
not the later carrier/slot expansion or any limiting-density theorem. -/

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

/-- Evaluation of the actual prelimit measure on a K_R^j test, using its
canonical zero extension. The measure is supported on precisely this window. -/
def prelimitWindowIntegral (B : SourceBundle A hcomplete) (g n : ℕ)
    (hs : WP.Stable g n) (R : ℝ) (j : ℕ) (f : WindowTuple R j → ℝ) : ℝ :=
  ∫ a, extendWindowTest f a ∂prelimitFactorialMeasure B g n hs R j

@[simp] theorem extendWindowTest_orderedTuple {R : ℝ} {j : ℕ}
    (f : WindowTuple R j → ℝ) (Gamma : SurfaceGroup) (fr : FrameBundle Gamma)
    (t : OrderedTuple (frameConfiguration Gamma R fr).atoms j) :
    extendWindowTest f (fun i => (t.val i).val) =
      f (orderedTupleInWindow Gamma R fr j t) :=
  extendWindowTest_apply f (orderedTupleInWindow Gamma R fr j t)

/-- Exact appT prelimit factorial formula for the SAME actual WP source,
with no continuity restriction on the arbitrary bounded Borel test. -/
theorem prelimit_window_identity (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B) (_Q : FixedFrameHaarGeometry)
    (S : PrimitiveSamplingMeasurability B)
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
  obtain ⟨C, hC⟩ := hbounded
  have hb : ∀ a, ‖extendWindowTest f a‖ ≤ max C 0 :=
    extendWindowTest_bound f (max C 0) (le_max_right _ _)
      (fun a => (hC a).trans (le_max_left _ _))
  simpa only [prelimitWindowIntegral, extendWindowTest_orderedTuple] using
    prelimit_factorial_identity_area B W S g n hs R hR hpos j (extendWindowTest f)
      (measurable_extendWindowTest f hf) (max C 0) hb

end WP.V5.Local.TupleIntegral
