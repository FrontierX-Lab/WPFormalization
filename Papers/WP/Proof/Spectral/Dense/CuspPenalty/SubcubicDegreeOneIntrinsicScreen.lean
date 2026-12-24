import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicDegreeOneScreenCollapse
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalJointOpeningScreen

/-! In the original subcubic spectral prefix the joint original rejection
screen is constructed from intrinsic cutoff failure on the actual caps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z
namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.Probability
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.EndpointWaists
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.CuspOpening WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Spectral.PlanarCutoffs

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (Col : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)

local notation "M" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)

/-- The actual positive-boundary opening comparison on almost every waist in each marked cap orbit. -/
def OriginalSubcubicPhysicalOpeningChart (b Cₐ Cₑ Cₙ : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∀ j : J, ∀ o : O j, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (V : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs V R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤
            ENNReal.ofReal (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2),
            (realize ∘ D.encode) X ∈ physicalBadOpeningFibre Slices (T.cut o.val)
              (T.cut_stable o.val) (originalCapOrbitChild T o) x a e →
            X ∈ oldBad ∪ {X | H₀ < originalWPNormalizedTileHeight D X}

/-- The Borel screen can be chosen jointly over the same actual positive BMZ chart. -/
theorem original_subcubic_exact_joint_opening_chart (b Cₐ Cₑ Cₙ : ℝ)
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hPhysicalChart : OriginalSubcubicPhysicalOpeningChart (W := W) Slices T n b Cₐ Cₑ Cₙ) :
    OriginalSubcubicExactJointOpeningChart W Slices T n b Cₐ Cₑ Cₙ := by
  intro R hR
  filter_upwards [eventually_ge_atTop (1:ℕ),hPhysicalChart R hR] with g hg hChart
  classical
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
  let H₀ := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H₀ + 2 + b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
  let L := fun j : J => capScoreRadius P g (n g) (j.val+2) R
  let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  choose B N hMeas hInv hSub hGap hMeasN hInvN hNull using (fun (j : J) (o : O j) =>
    original_cap_joint_wp_opening_bad_cover_with_null_error Slices T hg o
      (positiveWaistWindowMeasure (L j)) UpperHalfPlane.I a e hChoquet)
  refine ⟨B,N,hMeas,hInv,hSub,hGap,hMeasN,hInvN,hNull,?_⟩
  intro j o
  filter_upwards [hChart j o,hNull j o] with x hx hZero
  have hB : B j o x =ᵐ[G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
      ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
      ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o))] _
      := ae_eq_set.mpr ⟨measure_mono_null (hGap j o x) hZero,by
        rw [sdiff_eq_empty.mpr (hSub j o x),measure_empty]⟩
  obtain ⟨B₀,hs,V,S,D,realize,oldBad,hM,hD,hBad,hTile⟩ := hx
  refine ⟨B₀,hs,V,S,D,realize,oldBad,hM,hD,hBad,?_⟩
  have hMap : Measurable (realize ∘ D.encode) := hM.comp D.measurable_encode
  have hPres : Measure.QuasiMeasurePreserving (realize ∘ D.encode) (wpProbability G 0 (j.val+1+2))
      (G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
        ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
        ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o))) := by
    refine ⟨hMap,?_⟩
    rw [wpProbability,Measure.map_smul _ hMap.aemeasurable,←Measure.map_map hM D.measurable_encode,
      D.labelled_pushforward,Measure.map_smul _ hM.aemeasurable]
    exact (Measure.absolutelyContinuous_of_le hD).smul_left _
  filter_upwards [hTile,hPres.ae hB.mem_iff] with X hX hEq
  exact fun h => hX (hEq.mp h)

/-- The original dominated screen also has the chart used by the conditional spectral estimate. -/
theorem original_subcubic_joint_opening_chart (b Cₐ Cₑ Cₙ : ℝ)
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hPhysicalChart : OriginalSubcubicPhysicalOpeningChart (W := W) Slices T n b Cₐ Cₑ Cₙ) :
    OriginalSubcubicJointOpeningChart W Slices T n b Cₐ Cₑ Cₙ := by
  have hExact := original_subcubic_exact_joint_opening_chart W Slices T n b Cₐ Cₑ Cₙ hChoquet hPhysicalChart
  intro R hR
  filter_upwards [hExact R hR] with g h
  obtain ⟨E,_,hMeas,hInv,hSub,_,_,_,_,hDom⟩ := h
  refine ⟨E,hMeas,hInv,?_⟩
  intro j o
  filter_upwards [hDom j o] with x hx
  exact ⟨hSub j o x,hx⟩

include Slices MI Col in
/-- The subcubic spectral conclusion keeps only the physical opening
statement and the actual dominated degree-one chart as its opening premise. -/
theorem original_subcubic_wp_spectral_prefix_of_physical_degree_one_chart_ae
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hPhysicalChart : OriginalSubcubicPhysicalOpeningChart (W := W) Slices T n b Cₐ Cₑ Cₙ) :
    ∀ (r : ℕ) (J : ℝ≥0), 0<J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  refine original_subcubic_wp_spectral_prefix_of_degree_one_chart_ae W hG readout Slices T MI Col n β
    hn hCollapse hsub hLabels b Cₐ Cₑ Cₙ hb hA hE hN
    (original_subcubic_joint_opening_chart W Slices T n b Cₐ Cₑ Cₙ hChoquet hPhysicalChart)

end WP.V5.DenseCapCount
