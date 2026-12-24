import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeCutCandidate
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeUniqueFiniteSide
import Papers.WP.Proof.Local.ConformalWitness.CovolumeWindows.SourceAreaEscape
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameLargeSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameSeparation
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceRootFibreArea

/-! The X.1 prelimit event is bounded on the original WP sample by the
genuine nearby waist fibres. The cap cutoff precedes the local radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open Set Metric MeasureTheory Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup WP.V5.Local.Factorial
open WP.V5.Local.ParabolicMean WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.RawFibre
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  (C : QuotientClassicalGeometry)

private theorem original_waist_off_axis_of_large_area (Γ : SurfaceGroup) (a : PSL2) (x : ℍ)
    (M : ℝ≥0∞) (hA : M < area Γ (waistOpenSide Γ a x)) :
    x ∉ translatedAxis Γ a := by
  intro hx
  have hTrace := (projection_mem_trace_iff Γ a x).mpr hx
  have hNot : projection Γ x ∉ (projection Γ '' axisSet a)ᶜ := fun h => h hTrace
  rw [waistOpenSide,connectedComponentIn_eq_empty hNot,measure_empty] at hA
  exact (not_lt_of_ge (bot_le : 0 ≤ M)) hA

include C in
/-- Every frame in the actual two-side event lies in the physical tube of
a candidate waist on its own original unrooted WP surface. -/
theorem read_frame_two_large_sides_candidate
    {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (f : FrameBundle (SB.group g n hs X)) (D : Set ℍ) (R L m : ℝ) (K : ℕ)
    (hEvent : hasTwoLargeLocalWaistSides D R 0 L m
      (ENNReal.ofReal (2 * Real.pi * (K : ℝ))) (readFrameSurface (SB.group g n hs X) f)) :
    let Γ := SB.group g n hs X
    let l := CoherentLift.chosenSourceLift (A.model g n X).surface
    let := nativeMetric Γ
    let := CoherentLift.source_lift_discrete (A.model g n X).surface l
    let := CoherentLift.source_lift_free (A.model g n X).surface l
    ∃ c ∈ originalX1CandidateWaists A hc W0 hs X K L,
      infDist (frameBase Γ f) (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ R := by
  let B := A.model g n X
  let Γ := SB.group g n hs X
  let l := CoherentLift.chosenSourceLift B.surface
  let := CoherentLift.source_lift_discrete B.surface l
  let := CoherentLift.source_lift_free B.surface l
  let := nativeMetric Γ
  let β := sourceCuspEquiv W0 g n hs X
  let hFin := CoherentLift.source_lift_finite_area B.surface (hc g n X) l
  let M := ENNReal.ofReal (2 * Real.pi * (K : ℝ))
  obtain ⟨q,a,b,c,x,y,_,hNear,hPrim,hAx,hSimple,hAxis,hTrace,hcSimple,hLen,hTube,
    hCross,hX,hY⟩ := read_frame_two_large_sides_original C Γ l f D R 0 L m M hEvent
  let Δ := reframedSurface Γ q
  let lFrame := CoherentLift.classicalLift (Deck Δ) Δ.property.2
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  have hx := original_waist_off_axis_of_large_area Γ b (q • x) M hX
  have hy := original_waist_off_axis_of_large_area Γ b (q • y) M hY
  have hx' := (projection_avoids_original_trace_iff Γ l b c hTrace (q • x)).mpr hx
  have hy' := (projection_avoids_original_trace_iff Γ l b c hTrace (q • y)).mpr hy
  refine ⟨c,candidate_of_two_large_original_sides A hc W0 hs X K L c hLen.2 hcSimple
    (π (q • x)) (π (q • y)) hx' hy' ?_ ?_ ?_,hTube⟩
  · intro hTwo hSame
    have hSep := native_waist_separates_of_cut_components_two Γ l b hPrim hAx
      c hTrace hcSimple hFin β hTwo (q • x) hx
    let p : WaistSideRoot := ⟨((Δ,a),x),hNear.1.1,hNear.2.1,hCross.1⟩
    have hp : waistSeparates p :=
      (waistSeparates_from_frame_iff Γ q a b x l lFrame hAxis p.property
        ⟨hPrim.1,hAx,hx⟩).mp hSep
    have hOpp := singleWaistCrossing_not_sameWaistSide_of_separates Δ a x y
      hNear.1 hNear.2.1 hNear.2.2.1 hCross ⟨p,rfl,hp⟩
    apply hOpp
    have hOrig : sameWaistSide Γ b (q • x) (q • y) :=
      (sameWaistSide_iff_original_component Γ l b hPrim.1 hAx (q • x) (q • y)).mpr
        (by simpa only [← hTrace] using hSame)
    have h := (sameWaistSide_iff_native_component Γ l b hPrim.1 hAx (q • x) (q • y)).mp hOrig
    let := nativeMetric Δ
    let e := (nativeReframe Γ q).symm.toHomeomorph
    have he : e (projection Δ y) = projection Γ (q • y) := nativeReframe_symm_projection Γ q y
    have hImg : e '' waistOpenSide Δ a x = waistOpenSide Γ b (q • x) :=
      actual_waist_open_side_image_from_frame Γ q a b hAxis x
    rw [← hImg, ← he, e.injective.mem_set_image] at h
    exact (sameWaistSide_iff_native_component Δ lFrame a hNear.1.1 hNear.2.1 x y).mpr h
  · rwa [← original_waist_open_side_area Γ l b c hTrace (q • x) hx']
  · rwa [← original_waist_open_side_area Γ l b c hTrace (q • y) hy']

include MI S C in
/-- The genuine original WP rooted probabilities of the two-large-side
events have uniformly small prelimit mass at all fixed observation radii.
The length and root radius are the same ones in the original near-waist
event, and the area cutoff is chosen independently of the local radius. -/
theorem actual_wp_two_large_sides_prelimit_bounds
    (D : Set ℍ) (hD : D.Countable)
    (gs ns : ℕ → ℕ) (hStable : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (R L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ m : ℕ, ∀ᶠ k in atTop,
      (surfaceRootedWPLaw SB (gs k) (ns k) (hStable k)
        {Γ | hasTwoLargeLocalWaistSides D R 0 L m
          (ENNReal.ofReal (2 * Real.pi * (K : ℝ))) Γ}).toReal ≤ ε := by
  let b := 2 * (L : ℝ) * Real.sinh (R : ℝ)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))
  have hb' : 0 < b+1 := by positivity
  obtain ⟨K,hK⟩ := originalX1CandidateMajorant_eventually_small A hc T MI W0 S
    gs ns hStable hg lam hlam hd L (by positivity) (ε/(b+1)) (div_pos hε hb')
  refine ⟨K,fun m => ?_⟩
  filter_upwards [hK] with k hk
  let g := gs k
  let n := ns k
  let hs := hStable k
  let Mod := G.Moduli g n (fun _ => 0)
  let l (X : Mod) := CoherentLift.chosenSourceLift (A.model g n X).surface
  let (X : Mod) : DiscreteTopology (l X).group :=
    CoherentLift.source_lift_discrete (A.model g n X).surface (l X)
  let (X : Mod) : IsCancelSMul (l X).group ℍ :=
    CoherentLift.source_lift_free (A.model g n X).surface (l X)
  let E := {Γ | hasTwoLargeLocalWaistSides D R 0 L m
    (ENNReal.ofReal (2 * Real.pi * (K : ℝ))) Γ}
  have hE : MeasurableSet E := measurableSet_hasTwoLargeLocalWaistSides D hD R 0 L m _
  let W (X : Mod) := originalX1CandidateWaists A hc W0 hs X K L
  let F := originalX1CandidateMajorant A hc W0 hs K L
  have hLen (X : Mod) (c : Classes.Primitive (l X).group) (h : c ∈ W X) :
      Classes.length (l X).group c ≤ (L : ℝ) := by
    obtain ⟨σ,_,hEq⟩ := (mem_originalX1CandidateWaists A hc W0 hs X K L c).mp h
    rw [← hEq, nativeTuple, CoherentLift.primitiveEquiv_length]
    exact σ.property.2.2.2 0
  have hCard (X : Mod) : ((W X).card : ℝ) ≤ F X :=
    originalX1CandidateWaists_card_le A hc W0 hs X K L
  have h := surfaceRootedWPLaw_waist_fibre_area_le_of_count_majorant SB g n hs l
    E hE W R L (by positivity) (by positivity) hLen F hk.1 hCard
    (fun X f hEvent => read_frame_two_large_sides_candidate A hc W0 C hs X f D R L m K hEvent)
  calc
    _ ≤ b * (∫ X, F X ∂wpProbability G g n) / physicalArea g n := h
    _ = b * ((∫ X, F X ∂wpProbability G g n) / physicalArea g n) := mul_div_assoc _ _ _
    _ ≤ b * (ε/(b+1)) := mul_le_mul_of_nonneg_left hk.2 hb
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hb']; nlinarith only [hε]

include MI S C in
/-- Appendix X.1 finite-side existence on the very same original quenched
WP limit, assuming its established W.4 full-window convergence. -/
theorem ae_finite_waist_side_on_original_wp_limit
    (gs ns : ℕ → ℕ) (hStable : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (μ : Measure SurfaceGroup) [IsFiniteMeasure μ]
    (hTV : ∀ m : ℕ, Tendsto (fun k => totalVariationDistance
      ((surfaceRootedWPLaw SB (gs k) (ns k) (hStable k)).map (fun Γ => actualFullWindow Γ m))
      (μ.map (fun Γ => actualFullWindow Γ m))) atTop (𝓝 0)) :
    ∀ᵐ Γ ∂μ, ∀ a : PSL2, IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a →
      ∃ x : ℍ, x ∉ translatedAxis Γ a ∧ waistOpenSideArea Γ a x < ⊤ := by
  let (k : ℕ) : IsFiniteMeasure (surfaceRootedWPLaw SB (gs k) (ns k) (hStable k)) := by
    let := wpProbability_isFinite G (gs k) (ns k)
    constructor
    rw [surfaceRootedWPLaw, Measure.bind_apply MeasurableSet.univ
      (measurable_sourceSurfaceLaw SB (gs k) (ns k) (hStable k)).aemeasurable]
    have hOne (X : G.Moduli (gs k) (ns k) (fun _ => 0)) :
        surfaceFrameLaw (SB.cofiniteGroup (gs k) (ns k) (hStable k) X) univ = 1 := measure_univ
    simp only [hOne,lintegral_const,one_mul]
    exact measure_lt_top (wpProbability G (gs k) (ns k)) Set.univ
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  exact ae_finite_waist_side_of_prelimit_box_bounds D hD hDense μ
    (fun k => surfaceRootedWPLaw SB (gs k) (ns k) (hStable k)) hTV
    (actual_wp_two_large_sides_prelimit_bounds A hc T MI W0 S C D hD gs ns hStable hg lam hlam hd)

include MI S C in
/-- The finite-side assertion of Appendix X.1 for the original quenched WP law. On almost every limit
surface each actual simple primitive geodesic has a unique finite-area
complement component, on the same coherent quotient used downstream. -/
theorem ae_unique_finite_waist_side_on_original_wp_limit
    (gs ns : ℕ → ℕ) (hStable : ∀ k, WP.Stable (gs k) (ns k))
    (hMass : ∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (μ : Measure SurfaceGroup) [IsFiniteMeasure μ]
    (hTV : ∀ m : ℕ, Tendsto (fun k => totalVariationDistance
      ((surfaceRootedWPLaw SB (gs k) (ns k) (hStable k)).map (fun Γ => actualFullWindow Γ m))
      (μ.map (fun Γ => actualFullWindow Γ m))) atTop (𝓝 0)) :
    ∀ᵐ Γ ∂μ, ∀ l : SL2Lift (Deck Γ),
      let := CoherentLift.lift_discrete (Deck Γ) l
      let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let := CoherentLift.lift_free (Deck Γ) l
      ∀ c : Classes.Primitive l.group,
        InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
          (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
        ∃! U : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group),
          WP.Geometry.HyperbolicModel.OrbitSurface.area l.group U ≠ ⊤ ∧
          ∃ x ∉ Classes.trace l.group c, U = connectedComponentIn (Classes.trace l.group c)ᶜ x := by
  filter_upwards
    [ae_finite_waist_side_on_original_wp_limit A hc T MI W0 S C gs ns hStable hg lam hlam hd μ hTV,
      WP.V5.Local.ConformalWitness.CovolumeWindows.actual_source_limit_ae_infinite_area
        SB gs ns hStable hMass hg μ hTV] with Γ hSides hArea
  intro l
  exact unique_finite_coherent_waist_side Γ l
    (NativeQuotient.quotientGeometrySpecification_of_lift Γ l) hArea hSides

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
