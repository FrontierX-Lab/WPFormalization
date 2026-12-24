import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverMarkedMean
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCapFibre
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverTrialScales

/-! The actual positive opening error is threaded through the same WP
cubic-window cap mean. Its rejection count needs no shape independence
and no separately assumed numerical probability inequality. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.EndpointWaists
open WP.V5.DenseGeometry WP.V5.DenseShifts
open WP.V5.CuspOpening WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)

include MI in
/-- On the P.4 band, the mean number of actual bad caps is bounded by
`(p + C/H² + L²/16) μ`. The inputs concern the joint geometric screen and
its actual positive-chart realization. The scalar opening error is proved. -/
theorem exists_original_crossover_marked_bad_mean_from_opening (hn : DenseGrowth n)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W₀ hg) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let J := ↥(crossoverCapBand g)
      let L := crossoverCapLength g
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) L (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) L
        W₀ Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
        (p h : ℝ), 0 ≤ p → 2 ≤ h →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) →
      (∀ j o x, MeasurableSet (E j o x)) →
      (∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L) →
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (W : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs W R)
          (realize : PositiveOpeningCode N → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          Measure.map realize (positiveOpeningMeasure N (x.val 0)) =
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p ∧
          (openActualWPCusp D realize) ⁻¹' E j o x ⊆
            oldBad ∪ {X | h < originalWPNormalizedTileHeight D X}) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices L (β g) (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (p+C/h^2+L^2/16) *
          ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂wpProbability G g (n g) := by
  obtain ⟨C,hC,hFibre⟩ := actual_opened_cap_child_fibre_bad_probability T
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop (2:ℕ),
    crossover_cutoff_size_tendsto.eventually_ge_atTop (3:ℝ)] with g hg hn₂ hk₀
  have hk₁ : 3 ≤ crossoverCutoffSize g := by exact_mod_cast hk₀
  obtain ⟨F,hF,hEstimate⟩ := exists_original_crossover_marked_bad_mean_bound Slices T MI
    hg hn₂ (β g) (hLabels g (by unfold WP.Stable; omega))
  refine ⟨F,hF,?_⟩
  intro E p h hp hh hm hi hE hSource
  refine hEstimate E (ENNReal.ofReal (p+C/h^2+(crossoverCapLength g)^2/16))
    ENNReal.ofReal_ne_top hm hi hE ?_
  intro j o x hx
  have hLower := (crossover_cap_band_size j.property).1
  have hN : 2 ≤ j.val+1 := by omega
  obtain ⟨B,hs,W,R,D,realize,oldBad,hmR,hLaw,hOld,hOpen⟩ := hSource j o x hx
  have hResult := hFibre g (n g) (j.val+1) hN B hs W R D o x realize
    hmR hLaw oldBad (E j o x) (hE j o x) p h hp hh hOld hOpen
  refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0)) (by norm_num))

end WP.V5.DenseCapCount
