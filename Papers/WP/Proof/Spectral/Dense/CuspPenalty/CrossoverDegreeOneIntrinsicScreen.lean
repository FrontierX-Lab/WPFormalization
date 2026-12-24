import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverDegreeOneScreenCollapse
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalJointOpeningScreen

/-! The spectral prefix uses the derived original joint, invariant rejection
cover. The remaining opening premise concerns the actual positive chart and
the physical same-tile cutoff implication. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
local notation "M" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)

/-- The fixed cubic band of actual degree-one cutoffs and their old WP errors. -/
def OriginalCubicPhysicalOpeningChart (b Cₐ Cₑ Cₙ : ℝ) : Prop :=
  ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let K : ℝ := crossoverCutoffSize g
      let H₀ := crossoverTileThreshold g
      let Y := H₀+2+b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∀ j : J, ∀ o : O j, ∀ᵐ x ∂positiveWaistWindowMeasure L,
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

include Slices MI C₀ in
/-- The original finite-cubic spectral branch from the actual physical
degree-one opening. The measurable and invariant screen is constructed on
the original length face, then pulled back along the dominated chart. -/
theorem original_cubic_wp_spectral_prefix_of_physical_degree_one_chart_ae (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hPhysicalChart : OriginalCubicPhysicalOpeningChart T (W := W) Slices n b Cₐ Cₑ Cₙ) :
    ∀ (r : ℕ) (J : ℕ → ℝ≥0),
      (∀ᶠ g in atTop, supercriticalScale P g (n g) * crossoverTrialThreshold b Cₑ g ≤ (J g : ℝ)) →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow (J g)) < r}) atTop (𝓝 0) := by
  refine original_cubic_wp_spectral_prefix_of_degree_one_chart_ae T W hG readout Slices MI C₀ n β
    hn c hcubic₀ hcubic hLabels b Cₐ Cₑ Cₙ hb hA hE hN ?_
  filter_upwards [eventually_ge_atTop (1:ℕ),hPhysicalChart] with g hg hChart
  classical
  let J := ↥(crossoverCapBand g)
  let L := crossoverCapLength g
  let K : ℝ := crossoverCutoffSize g
  let H₀ := crossoverTileThreshold g
  let Y := H₀+2+b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
  let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  choose B hMeas hInv hSub hAE using (fun (j : J) (o : O j) =>
    original_cap_joint_wp_opening_bad_cover Slices T hg o (positiveWaistWindowMeasure L)
      UpperHalfPlane.I a e hChoquet)
  refine ⟨B,hMeas,hInv,?_⟩
  intro j o
  filter_upwards [hChart j o,hAE j o] with x hx hB
  refine ⟨hSub j o x,?_⟩
  obtain ⟨B₀,hs,V,R,D,realize,oldBad,hM,hD,hBad,hTile⟩ := hx
  refine ⟨B₀,hs,V,R,D,realize,oldBad,hM,hD,hBad,?_⟩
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

end WP.V5.DenseCapCount
