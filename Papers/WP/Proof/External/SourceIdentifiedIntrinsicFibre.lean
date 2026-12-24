import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.SourceScope
import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.SortedFibreMeasure
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibre

/-! ONE independently approved proof-only ordinary input: Root review
positive-nonsimple-intrinsic-source-approval/approval.json, SHA f5e35085....
Huang2611.01477v1 pp18–20, (3.22)–(3.25) and the following boundary-Borel
paragraph. The proof uses the original core and fixed-WP transport.
This does not supply any Ω result, global ambient orbital law, W7 identity,
normalized-carrier reconstruction, tuple budget or common source inhabitant. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional.Classical
open WP WP.External WP.V5.Spectral WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open MeasureTheory WP.V5.Spectral.ActualTraceReview WP.V5.AllFaceOrbital
open scoped ENNReal

/-- EXACT approved narrow normal source target, not the old broad
HuangCarrierGeometry. No extra geometric or statistical field is added. -/
theorem intrinsic_fibre_source
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : AmbientRealization H} {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
    (W0 : ClassicalWPSource B0) (Slices : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u, v, w} G)
    (_N : NativeBorderedFamilySource Slices M) :
    ClassicalIntrinsicFibreTarget W0 Slices M _N := by
  obtain ⟨C, hC, hInput⟩ := native_intrinsic_filling_inputs W0 Slices M _N
  obtain ⟨K, hK, hBound⟩ := intrinsicFibreBounds_of_pointwise G M C hC
    (fun h a k hs _ x hx X => (hInput h a k hs x hx X).1)
    (fun h a k hs _ x hx X => (hInput h a k hs x hx X).2)
  refine ⟨K, hK, ?_⟩
  intro h a k hs hk f T B hf
  obtain ⟨hJoint, hMeas⟩ :=
    measurable_cusp_first_intrinsic_fibre W0 Slices M _N h a k hs hk f T B hf
  refine ⟨hJoint, ?_⟩
  intro x hx
  obtain ⟨hPoint, hFibre⟩ := hBound h a k hs hk x hx f T B hf
  have : IsFiniteMeasure (G.wpMeasure h (a + k) (carrierBoundaryLengths a x)) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume h (a + k) _ hs (carrier_lengths_nonnegative a x hx))⟩
  refine ⟨Integrable.of_bound (hMeas x hx).aestronglyMeasurable
    (K * (carrierComplexity h a k : ℝ) * (1 + T) * Real.exp T * B) ?_, hFibre⟩
  exact Filter.Eventually.of_forall (fun X => by simpa only [Real.norm_eq_abs] using hPoint X)

end WP.V5.Stage1.NonsimpleFunctional.Classical
