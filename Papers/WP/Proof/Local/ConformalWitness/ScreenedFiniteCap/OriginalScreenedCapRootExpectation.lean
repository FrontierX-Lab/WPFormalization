import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFrameCensus
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw

/-! Exact disintegration of the original screened root count on the WP law. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.WordGraphBorel WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n)

set_option maxHeartbeats 500000 in
-- The original frame and rooted WP integrals are identified on the same surface.
open scoped Classical in
/-- The original WP-rooted expectation is the exact finite screened
census under its same original WP and normalized frame measures. -/
theorem actual_wp_native_screened_expectation_eq_frame_census
    {Q : CofiniteSurfaceGroup} {k m : ℕ} (R : PeripheralSystem Q.val k)
    {Z : Set (Fin k)} (σ : Set (TotalModuli R Z)) (hσ : MeasurableSet σ)
    (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (j : ℕ) (d L t : ℝ)
    (hA : ∀ X : G.Moduli g n (fun _ => 0),
      2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area (SB.group g n hs X) univ) :
    let accepts := fun p : WaistSideRoot =>
      groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
    (∫⁻ Γ, nativeOpenCapRootCount accepts j d L Γ ∂surfaceRootedWPLaw SB g n hs) =
      ∫⁻ X : G.Moduli g n (fun _ => 0), ∫⁻ f,
        originalScreenedFrameCapCensus A hc W hs X R σ j d L t f
        ∂normalizedFrameMeasure (SB.group g n hs X) ∂wpProbability G g n := by
  let accepts := fun p : WaistSideRoot =>
    groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
  let N := nativeOpenCapRootCount accepts j d L
  have hShape : MeasurableSet
    {p : WaistSideRoot | groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)} :=
    (measurableSet_groupInIntrinsicFrickeScreen R Z σ b hb hσ).preimage measurable_waistSideGroup
  let depthCoordinates (p : WaistSideRoot) : (SurfaceGroup × ℍ) × ℝ :=
    ((waistSideGroup p, p.val.2), t)
  have hCoordinates : Measurable depthCoordinates :=
    (measurable_waistSideGroup.prodMk (measurable_snd.comp measurable_subtype_coe)).prodMk
      measurable_const
  have hDepth : MeasurableSet {p : WaistSideRoot | waistSideDeepCusp p t} :=
    measurableSet_groupDeepCusp.preimage hCoordinates
  have hMask : MeasurableSet {p | accepts p} := hShape.inter hDepth.compl
  have hMeas : Measurable N := measurable_nativeOpenCapRootCount accepts hMask j d L
  have hMatch (X : G.Moduli g n (fun _ => 0)) :
      (∫⁻ Δ, N Δ ∂surfaceFrameLaw (SB.cofiniteGroup g n hs X)) =
        ∫⁻ f, originalScreenedFrameCapCensus A hc W hs X R σ j d L t f
          ∂normalizedFrameMeasure (SB.group g n hs X) := by
    let Γ := SB.group g n hs X
    have hLaw : surfaceFrameLaw (SB.cofiniteGroup g n hs X) =
        (normalizedFrameMeasure Γ).map (readFrameSurface Γ) :=
      surfaceFrameLaw_eq_frame_read (SB.cofiniteGroup g n hs X)
    rw [hLaw, lintegral_map hMeas (measurable_readFrameSurface Γ)]
    apply lintegral_congr
    intro f
    have hRep : frameProjection Γ (Quotient.out f) = f := Quotient.out_eq f
    have hCap := actual_wp_native_screened_frame_census A hc W hs X R σ j d L t
      (Quotient.out f) (hA X)
    change N (readFrameSurface Γ (frameProjection Γ (Quotient.out f))) =
      originalScreenedFrameCapCensus A hc W hs X R σ j d L t f at hCap
    rwa [hRep] at hCap
  change (∫⁻ Γ, N Γ ∂surfaceRootedWPLaw SB g n hs) = _
  exact (Measure.lintegral_bind (measurable_sourceSurfaceLaw SB g n hs).aemeasurable
    hMeas.aemeasurable).trans (lintegral_congr hMatch)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
