import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadCount
import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset

/-! The original WP star intensity can be computed using the literal
geometric cut catalogue. The old orbit sum provides its checked
coefficient kernel and does not assign a numerical tag to a native tuple. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.Local.PositiveCutCount WP.V5.Stage1.SinglePlanar
open WP.RandomGeometry WP.Critical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- A count of geometric native simple disjoint tuples, each checked
against its own true descriptor before the original planar star count. -/
def nativePlanarStarWindowCount (k : Fin r → ℕ) (W : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑ o : GeneralPlanarStarOrbit T g n r k, trueShapeLengthSum A hc β (T.cut o.val) W (fun _=>1) X

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- An arbitrary nonnegative Borel test of the original physical
star lengths has the same exact WP law on the native catalogue.
In particular a score window can vary edge by edge with its cap mark. -/
theorem native_planar_star_weighted_window_law
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (k : Fin r → ℕ) (W : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let Z (X : G.Moduli g n (fun _=>0)) := ∑ o : GeneralPlanarStarOrbit T g n r k,
      trueShapeLengthSum A hc β (T.cut o.val) W F X
    let w := fun x => cutLengthTest r W x * F x
    Measurable Z ∧ (∫⁻ X, Z X ∂wpProbability G g n) =
      ∫⁻ X, generalPlanarStarWindowSum T g n r k w X ∂wpProbability G g n := by
  intro Z w
  have hw : Measurable w := (cutLengthTest_measurable r W).mul hF
  have law := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hg
  have he (o : GeneralPlanarStarOrbit T g n r k) :
      Measurable (trueShapeLengthSum A hc β (T.cut o.val) W F) ∧
      (∫⁻ X, trueShapeLengthSum A hc β (T.cut o.val) W F X ∂G.wpMeasure g n (fun _=>0)) =
        ∫⁻ X, T.orbitSum o.val w X ∂G.wpMeasure g n (fun _=>0) := by
    have h := law hLabels h11 h20 r (T.cut o.val) (T.cut_stable o.val)
      (T.cut_connected o.val) (T.cut_euler o.val) W F hF
    refine ⟨h.1,?_⟩
    rw [h.2,MI.orbit_integral o.val hg h11 h20 w hw]
    congr 1
    simpa only [w,mul_assoc] using positive_box_kernel_eq r W
      (fun x => F x * ENNReal.ofReal ((T.cut o.val).volumeProduct G x))
  have hm (o : GeneralPlanarStarOrbit T g n r k) :=
    MI.orbitSum_measurable o.val w hw
  refine ⟨Finset.measurable_sum _ (fun o _ => (he o).1),?_⟩
  simp only [Z,generalPlanarStarWindowSum,tsum_fintype]
  rw [lintegral_finsetSum _ (fun o _ => (he o).1),lintegral_finsetSum _ (fun o _ => hm o)]
  apply Finset.sum_congr rfl
  intro o _
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul,(he o).2]

include Slices MI in
/-- Exact original star intensity on the same WP sample. In particular it
applies to the native marked one-waist candidates and the actual disjoint
pair whose singleton trial regions are reconstructed by native coarsening. -/
theorem native_planar_star_window_count_law
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (k : Fin r → ℕ) (W : ℝ) :
    Measurable (nativePlanarStarWindowCount A hc T β k W) ∧
      (∫⁻ X, nativePlanarStarWindowCount A hc T β k W X ∂wpProbability G g n) =
        ∫⁻ X, generalPlanarStarWindowSum T g n r k
          (pantsWindowTest (fun _ => Icc (0:ℝ) W)) X ∂wpProbability G g n := by
  have h := native_planar_star_weighted_window_law A hc T β W₀ Slices MI hg hLabels h11 h20 k W
    (fun _ => 1) measurable_const
  have hw : (fun x : Fin r → ℝ => cutLengthTest r W x * (1:ℝ≥0∞)) =
      pantsWindowTest (fun _ => Icc 0 W) := by
    funext x
    rw [mul_one,cutLengthTest_eq_pantsWindowTest]
  change Measurable (nativePlanarStarWindowCount A hc T β k W) ∧
    (∫⁻ X, nativePlanarStarWindowCount A hc T β k W X ∂wpProbability G g n) =
      ∫⁻ X, generalPlanarStarWindowSum T g n r k
        (fun x => cutLengthTest r W x * (1:ℝ≥0∞)) X ∂wpProbability G g n at h
  rwa [hw] at h

include Slices MI in
/-- The true one-waist native count has exactly the original paper mean
at every positive physical window and every cusp number. -/
theorem native_one_waist_window_count_law
    (hg : WP.Stable g n) (hg₁ : 1 ≤ g) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (k : ℕ) (W : ℝ) :
    Measurable (nativePlanarStarWindowCount A hc T β (fun _ : Fin 1 => k) W) ∧
      (∫⁻ X, nativePlanarStarWindowCount A hc T β (fun _ : Fin 1 => k) W X ∂wpProbability G g n) =
        ∫⁻ X, (H.planarCount X k W:ℝ≥0∞) ∂wpProbability G g n := by
  obtain ⟨hm,h⟩ := native_planar_star_window_count_law A hc T β W₀ Slices MI hg hLabels h11 h20
    (fun _ : Fin 1 => k) W
  exact ⟨hm,h.trans (lintegral_congr fun X => (single_planar_count_eq_star T hg₁ X k W).symm)⟩

end WP.V5.DenseCapCount
