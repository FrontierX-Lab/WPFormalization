import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadWindow
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCapFibre
import Papers.WP.Proof.RandomGeometry.V5Dense.SignedParentShift.DenseFixed

/-! The original (P.3) count uses the very same selected physical
child for its marked test and for the WP opening mixture. The fibre
quadratic remainder is proved from its actual waist index, before
the original P.1 weighted coefficient estimate is applied. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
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
/-- Quantitative (P.3) given the joint physical screen and the
same exact positive BMZ law on each selected child, without a
separately assumed conditional probability inequality. -/
theorem exists_original_marked_bad_window_mean_from_opening (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (t : ℝ) (ht : 0 ≤ t)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W₀ hg) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) t
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
        W₀ Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
        (p h : ℝ), 0 ≤ p → 2 ≤ h →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) →
      (∀ j o x, MeasurableSet (E j o x)) →
      (∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L j) →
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
        ∑ j : J, originalMarkedBadCapCount T Slices (L j) (β g) (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (4*t^2*(p+C/h^2)+(t^4/4)*
          (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4)) := by
  classical
  obtain ⟨C,hC,hFibre⟩ := actual_opened_cap_child_fibre_bad_probability T
  refine ⟨C,hC,?_⟩
  filter_upwards [exists_original_marked_bad_window_mean_bound Slices T MI n hn hsub t ht β hLabels,
    (WP.V5.Stage1.SignedParentShift.dense_epsilon_tendsto_zero n hn).eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with g hWindow hε
  dsimp only at hWindow ⊢
  obtain ⟨F,hF,hEstimate⟩ := hWindow
  refine ⟨F,hF,?_⟩
  intro E p h hp hh hm hi hE hSource
  have hd : 0 ≤ p+C/h^2 := add_nonneg hp (by positivity)
  apply hEstimate E (p+C/h^2) hd hm hi hE
  intro j o x hx
  have hJ : j.val ≠ 0 := by
    intro hj
    have hIndex : j.val ∈ capScoreMarkIndices g (n g) (Icc (1:ℝ) 2) := j.property
    unfold capScoreMarkIndices at hIndex
    simp only [Finset.mem_filter] at hIndex
    have hl : 1 ≤ capMark g (n g) (j.val+2) := hIndex.2.1
    rw [hj] at hl
    norm_num [capMark] at hl
    exact hε.not_ge hl
  have hN : 2 ≤ j.val+1 := by omega
  obtain ⟨B,hs,W,R,D,realize,oldBad,hmR,hLaw,hOld,hOpen⟩ := hSource j o x hx
  have hResult := hFibre g (n g) (j.val+1) hN B hs W R D o x realize
    hmR hLaw oldBad (E j o x) (hE j o x) p h hp hh hOld hOpen
  refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0)) (by norm_num))

end WP.V5.DenseCapCount
