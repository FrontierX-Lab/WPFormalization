import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadCount
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean

/-! The marked error is normalized by the original cubic-window mean
on the same WP source, using the full one-cut marked integrals. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set MeasureTheory Finset
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {g n : ℕ}

include MI in
/-- The original cubic-window marked bad count has mean at most its
common fibre error times the very same original expected cap count.
Each selected screen remains on the actual planar child and its
original boundary length.
The fibre bounds are needed only for almost every physical
waist length under the same disintegration. -/
theorem exists_original_crossover_marked_bad_mean_bound_ae
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W0 (by unfold WP.Stable; omega)) :
    let J := ↥(crossoverCapBand g)
    let W := crossoverCapLength g
    let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n) (k:=j.val+2)
    ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) W β o,
      (∀ j o, PointwiseReindexedFamily A hc β (T.cut o.val) W
        W0 Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
        (a : ℝ≥0∞), a ≠ ⊤ →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W0 Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure W,
        Nonempty (PieceTuple (G:=G) (T.cut o.val) x.val) →
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E j o x) ≤ a) →
      let B := fun X : G.Moduli g n (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices W β (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g n) ≤
        a * ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂wpProbability G g n := by
  classical
  dsimp only
  let I := crossoverCapBand g
  let J := ↥I
  let W := crossoverCapLength g
  choose F hF hBound using fun j : J => exists_original_bad_cap_count_mean_bound_ae T Slices MI
    (k:=j.val+2) W β hg hn hLabels
  refine ⟨F,hF,?_⟩
  intro E a ha hm hi hp
  have hFor (j : J) := hBound j (E j) a ha (hm j) (hi j) (hp j)
  refine ⟨Finset.measurable_sum _ (fun j _ => (hFor j).1),?_⟩
  rw [lintegral_finsetSum _ (fun j _ => (hFor j).1)]
  refine (Finset.sum_le_sum (fun j _ => (hFor j).2)).trans_eq ?_
  rw [←Finset.mul_sum]
  congr 1
  rw [Finset.sum_coe_sort I (fun j =>
    ∫⁻ X : G.Moduli g n (fun _=>0), (H.planarCount X (j+2) W:ℝ≥0∞) ∂wpProbability G g n)]
  simp only [originalCrossoverCapCount,Nat.cast_sum]
  let f (j : ℕ) (X : G.Moduli g n (fun _=>0)) := (H.planarCount X (j+2) W:ℝ≥0∞)
  change (∑ j ∈ I, ∫⁻ X, f j X ∂wpProbability G g n) =
    ∫⁻ X, (∑ j ∈ I, f j X) ∂wpProbability G g n
  have hf (j : ℕ) : Measurable (f j) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (H.measurable_planarCount g n (j+2) W)
  exact (lintegral_finsetSum I (fun j _ => hf j)).symm

include MI in
/-- Pointwise-fibre version of the original marked mean bound. -/
theorem exists_original_crossover_marked_bad_mean_bound
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W0 (by unfold WP.Stable; omega)) :
    let J := ↥(crossoverCapBand g)
    let W := crossoverCapLength g
    let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n) (k:=j.val+2)
    ∃ F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) W β o,
      (∀ j o, PointwiseReindexedFamily A hc β (T.cut o.val) W
        W0 Slices (T.cut_stable o.val) (F j o)) ∧
      ∀ (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
        (a : ℝ≥0∞), a ≠ ⊤ →
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) →
      (∀ j o, InvariantObservable W0 Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E j o))) →
      (∀ j o x, MeasurableSet (E j o x)) →
      (∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ W) →
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E j o x) ≤ a) →
      let B := fun X : G.Moduli g n (fun _=>0) =>
        ∑ j : J, originalMarkedBadCapCount T Slices W β (F j) (E j) X
      Measurable B ∧
      (∫⁻ X, B X ∂wpProbability G g n) ≤
        a * ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂wpProbability G g n := by
  dsimp only
  obtain ⟨F,hF,hBound⟩ := exists_original_crossover_marked_bad_mean_bound_ae Slices T MI hg hn β hLabels
  refine ⟨F,hF,?_⟩
  intro E a ha hm hi _hE hp
  refine hBound E a ha hm hi ?_
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow (crossoverCapLength g))] with x hx
  exact fun _ => hp j o x hx


end WP.V5.DenseCapCount
