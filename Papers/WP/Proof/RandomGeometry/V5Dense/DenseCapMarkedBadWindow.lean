import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadCount
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapBadWindowBound

/-! Equation (P.3) from the original window count, retaining the
measurable physical screen and its explicit fibre bound. -/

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

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)

include MI in
/-- Quantitative conditional (P.3). At each original sampled cap the
indicator tests its actual genus-zero child with the same physical
length. The old cutoff and height costs are collected in (d).
The full screen's Borel and intrinsic geometric properties, and its
fibre bound from O.2, are the unresolved input.
The fibre bounds are needed only for almost every physical
waist length under the same disintegration. -/
theorem exists_original_marked_bad_window_mean_bound_ae (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (t : ℝ) (ht : 0 ≤ t)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W0 hg) :
    ∀ᶠ g in atTop,
      let J := ↥(capScoreMarkIndices g (n g) (Icc 1 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) t
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
        W0 Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
      (d : ℝ), 0 ≤ d →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W0 Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
        Nonempty (PieceTuple (G:=G) (T.cut o.val) x.val) →
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E j o x) ≤ ENNReal.ofReal (d+(L j)^2/16)) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices (L j) (β g) (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (4*t^2*d+(t^4/4)*
          (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4)) := by
  classical
  filter_upwards [subcubic_weighted_bad_cap_intensity_bound H T MI n hn hsub t ht,
    eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hBudget hg hng
  dsimp only
  let I := capScoreMarkIndices g (n g) (Icc 1 2)
  let J := ↥I
  let L := fun j : J => capScoreRadius P g (n g) (j.val+2) t
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  choose F hF hBound using fun j : J => exists_original_bad_cap_count_mean_bound_ae T Slices MI
    (k:=j.val+2) (L j) (β g) hg hng (hLabels g hs)
  refine ⟨F,hF,?_⟩
  intro E d hd hm hi hp
  have hEach (j : J) :=
    hBound j (E j) (ENNReal.ofReal (d+(L j)^2/16)) ENNReal.ofReal_ne_top (hm j) (hi j) (hp j)
  refine ⟨Finset.measurable_sum _ (fun j _ => (hEach j).1),?_⟩
  rw [lintegral_finsetSum _ (fun j _ => (hEach j).1)]
  refine (Finset.sum_le_sum (fun j _ => (hEach j).2)).trans ?_
  apply Eq.trans_le _ (hBudget d hd)
  exact Finset.sum_coe_sort I (fun j =>
    ENNReal.ofReal (d+capScoreRadius P g (n g) (j+2) t ^ 2/16) *
      (∫⁻ X : G.Moduli g (n g) (fun _=>0),
        (H.planarCount X (j+2) (capScoreRadius P g (n g) (j+2) t) : ℝ≥0∞)
        ∂wpProbability G g (n g)))

include MI in
/-- Pointwise-fibre version of the original marked mean bound. -/
theorem exists_original_marked_bad_window_mean_bound (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (t : ℝ) (ht : 0 ≤ t)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
    (hLabels : ∀ g, ∀ hg : WP.Stable g (n g), SourceLabelsAgree A hc (β g) W0 hg) :
    ∀ᶠ g in atTop,
      let J := ↥(capScoreMarkIndices g (n g) (Icc 1 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) t
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
        W0 Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
      (d : ℝ), 0 ≤ d →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W0 Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E j o))) →
      (∀ j o x, MeasurableSet (E j o x)) →
      (∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L j) →
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E j o x) ≤ ENNReal.ofReal (d+(L j)^2/16)) →
      let B := fun X : G.Moduli g (n g) (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices (L j) (β g) (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (4*t^2*d+(t^4/4)*
          (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4)) := by
  filter_upwards [exists_original_marked_bad_window_mean_bound_ae Slices T MI n hn hsub t ht β hLabels]
    with g hBound
  dsimp only at hBound ⊢
  obtain ⟨F,hF,hBound⟩ := hBound
  refine ⟨F,hF,?_⟩
  intro E d hd hm hi _hE hp
  refine hBound E d hd hm hi ?_
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow
    (capScoreRadius P g (n g) (j.val+2) t))] with x hx
  exact fun _ => hp j o x hx


end WP.V5.DenseCapCount
