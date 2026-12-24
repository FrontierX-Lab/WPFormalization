import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeRootCount
import Papers.WP.Proof.Local.FrameRight.SurfaceLaw
import Papers.WP.Proof.Local.Joint.FrameBase

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.RawFibre WP.V5.Stage1.TrueCutRecording WP.V5.GenuineChildCut
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.RandomGeometry WP.V5.Stage1.PositivePlanar

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n j : ℕ} (hs : WP.Stable g n) (hg : 2 ≤ g) (L : ℝ)
  {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))

local notation "β" => sourceCuspEquiv W g n hs
local notation "B₀" X => A.model g n X
local notation "Γ₀" X => SB.group g n hs X
local notation "l₀" X => WP.V5.Stage1.CoherentLift.chosenSourceLift (BorderedGeometry.surface (B₀ X))
local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (l₀ X).group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete (B₀ X).surface (l₀ X)
local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (l₀ X).group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free (B₀ X).surface (l₀ X)
local notation "D[" f "]" => generalPlanarStarCut g n 1 (fun _ => j+2) f
local notation "stD[" f "]" => generalPlanarStarCut_stable g n 1 (fun _ => j+2) f hg (fun _ => by omega)
local notation "cap" => Fin.succ (0 : Fin 1)
local notation "test[" f "]" => cutOffIntrinsicFrickeScreen R σ W S D[f] stD[f] cap

/-- The Borel omitted-cap observable on the literally re-rooted original
WP law is bounded by its marked physical child and area-root integral. -/
theorem actual_wp_offFricke_count_mean_le_of_labelled_fibres
    (F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      PieceTuple (G:=G) D[f] (actualLengths A hc β D[f] L p).val)
    (hF : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      ∃ e : MulticurveCutData.Isomorphism (actualDescriptor A hc β D[f] L p) D[f],
        test[f] (decode A hc β D[f] L W S stD[f] (F f) p) =
          physicalOffIntrinsicFrickeScreen R σ
            (actualPiece A hc β D[f] L p (e.vertexEquiv.symm cap)).model.surface)
    (d : ℝ) (hMeas : Measurable (nativeOpenCapRootCount
      (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)) j d L)) :
    (∫⁻ Γ, nativeOpenCapRootCount (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p))
        j d L Γ ∂surfaceRootedWPLaw SB g n hs) ≤
      ∫⁻ X, ∫⁻ q, (∑ f : PlanarLabelBlocks n 1 (fun _ => j+2),
        originalOffFrickeInsideRootSum hc hs L W S D[f] stD[f] R σ cap (F f) j X q)
        ∂WP.V5.Local.Representation.areaRootLaw (Γ₀ X) ∂wpProbability G g n := by
  let N := nativeOpenCapRootCount (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)) j d L
  change (∫⁻ Γ, N Γ ∂surfaceRootedWPLaw SB g n hs) ≤ _
  rw [surfaceRootedWPLaw,Measure.lintegral_bind
    (measurable_sourceSurfaceLaw SB g n hs).aemeasurable hMeas.aemeasurable]
  apply lintegral_mono
  intro X
  let Γ := Γ₀ X
  let A₀ (q : OrbitSurface Γ) := ∑ f : PlanarLabelBlocks n 1 (fun _ => j+2),
    originalOffFrickeInsideRootSum hc hs L W S D[f] stD[f] R σ cap (F f) j X q
  have hA : Measurable A₀ := Finset.measurable_sum _ (fun f _ =>
    measurable_originalOffFrickeInsideRootSum hc hs L W S D[f] stD[f] R σ cap (F f) j X)
  change (∫⁻ Δ, N Δ ∂surfaceFrameLaw (SB.cofiniteGroup g n hs X)) ≤
    ∫⁻ q, A₀ q ∂WP.V5.Local.Representation.areaRootLaw Γ
  rw [surfaceFrameLaw_eq_frame_read]
  change (∫⁻ Δ, N Δ ∂(normalizedFrameMeasure Γ).map (readFrameSurface Γ)) ≤
    ∫⁻ q, A₀ q ∂WP.V5.Local.Representation.areaRootLaw Γ
  have hN : Measurable N := hMeas
  rw [lintegral_map hN (measurable_readFrameSurface Γ),←frameBase_map_normalized,
    lintegral_map hA (measurable_frameBase Γ)]
  exact lintegral_mono (actual_wp_frame_offFricke_root_count_le hc W S hs hg L R σ F hF X d)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
