import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadMean
import Papers.WP.Proof.Local.BoundedCarrierCounting.PositiveLengths
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegration

/-! Compare the marked actual cap expectation with the original unmarked
star sum at the same physical window. The two means have the same WP
product and length variables. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.BoundedCarrierCount
open WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {g n : ℕ} (W : ℝ)
  (beta : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

include MI in
/-- Same-orbit normalization for the length-prefix constant test of the
already constructed actual full child family. It uses equality of
the two integral kernels, including the zero-length stratum. -/
private theorem genuine_one_cut_constant_mean (o : T.Orbit g n 1)
    (hg : WP.Stable g n) (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (F : ∀ p : ActualPoint A hc beta (T.cut o) W,
      PieceTuple (G:=G) (T.cut o) (actualLengths A hc beta (T.cut o) W p).val)
    (hLaw : DisintegrationConclusions A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F)
    (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    (∫⁻ X, trueShapeSum A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F (fun _ => a) X
      ∂wpProbability G g n) =
    a * ∫⁻ X, T.orbitSum o (pantsWindowTest (fun _ => Icc 0 W)) X ∂wpProbability G g n := by
  let D := T.cut o
  let φ := pantsWindowTest (fun _ : Fin 1 => Icc 0 W)
  let f := fun x : Fin 1 → ℝ =>
    ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e)
  obtain ⟨_,_,hRaw⟩ := hLaw (fun _ => a) measurable_const (fun _ _ _ => rfl)
  have hProduct (x : PositiveLengths 1) :
      pieceWP (G:=G) D x.val univ = ENNReal.ofReal (D.volumeProduct G x.val) := by
    let μ i := G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)
    let : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨lt_top_iff_ne_top.mpr
      (G.finite_volume _ _ _ (T.cut_stable o i) (cutLengthFace D x i).nonnegative)⟩
    change (Measure.pi μ) univ = _
    rw [Measure.pi_univ]
    unfold MulticurveCutData.volumeProduct wpVolume
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl (fun i _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
  have hInd (x : Fin 1 → ℝ) (hx : ∀ e, 0 ≤ x e) :
      ({t : Fin 1 → ℝ | ∀ e, 0 < t e ∧ t e ≤ W}).indicator f x =
        φ x * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e) := by
    by_cases hp : ∀ e, 0 < x e ∧ x e ≤ W
    · rw [indicator_of_mem (show x ∈ {t : Fin 1 → ℝ | ∀ e, 0 < t e ∧ t e ≤ W} from hp)]
      have hW := fun e => (hp e).2
      simp [f,φ,pantsWindowTest,hx,hW]
    · rw [indicator_of_notMem (show x ∉ {t : Fin 1 → ℝ | ∀ e, 0 < t e ∧ t e ≤ W} from hp)]
      by_cases hW : ∀ e, x e ≤ W
      · have hz : x 0 = 0 := by
          by_contra hn
          apply hp
          intro e
          have h : x e = x 0 := congrArg x (Subsingleton.elim _ _)
          exact ⟨h ▸ lt_of_le_of_ne (hx 0) (Ne.symm (show x 0 ≠ 0 from hn)),hW e⟩
        simp [hz]
      · have hno : ¬ ∀ e, x e ∈ Icc (0:ℝ) W := fun ht => hW (fun e => (ht e).2)
        have he : φ x = 0 := by
          unfold φ pantsWindowTest
          exact ite_eq_right hno
        rw [he,zero_mul,zero_mul]
  have hBox :
      (∫⁻ x : PositiveLengths 1 in {x | ∀ e, x.val e ≤ W}, f x.val ∂positiveLengthMeasure) =
      ∫⁻ x : Fin 1 → ℝ in {x | ∀ e, 0 ≤ x e},
        φ x * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e) := by
    rw [positive_length_box_lintegral_eq]
    let S := {x : Fin 1 → ℝ | ∀ e, 0 < x e ∧ x e ≤ W}
    let R := {x : Fin 1 → ℝ | ∀ e, 0 ≤ x e}
    have hS : MeasurableSet S := by
      simpa only [S,Set.ofPred_forall] using MeasurableSet.iInter (fun e : Fin 1 =>
        (show MeasurableSet {x : Fin 1 → ℝ | 0 < x e ∧ x e ≤ W} from
          (measurableSet_lt measurable_const (measurable_pi_apply e)).inter
            (measurableSet_le (measurable_pi_apply e) measurable_const)))
    have hR : MeasurableSet R := pants_orthant_measurable 1
    have hSub : S ⊆ R := fun x hx e => (hx e).1.le
    change (∫⁻ x in S, f x) = _
    rw [←Measure.restrict_restrict_of_subset hSub,←lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hR] with x hx
    exact hInd x hx
  have hInner (x : PositiveLengths 1) :
      (∫⁻ (_ : PieceTuple (G:=G) D x.val), a ∂pieceWP (G:=G) D x.val) *
        ∏e,ENNReal.ofReal (x.val e) = a*f x.val := by
    rw [lintegral_const,hProduct,mul_assoc]
  have hFirst : (∫⁻ X, trueShapeSum A hc beta D W W0 Slices (T.cut_stable o) F (fun _ => a) X
      ∂G.wpMeasure g n (fun _=>0)) =
      a * ∫⁻ X, T.orbitSum o φ X ∂G.wpMeasure g n (fun _=>0) := by
    rw [hRaw]
    have hi :
        (∫⁻ x : PositiveLengths 1 in {x | ∀ e, x.val e ≤ W},
          (∫⁻ (_ : PieceTuple (G:=G) D x.val), a ∂pieceWP (G:=G) D x.val) *
          ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure) =
        a * ∫⁻ x : PositiveLengths 1 in {x | ∀ e, x.val e ≤ W}, f x.val ∂positiveLengthMeasure := by
      rw [←lintegral_const_mul' _ _ ha]
      exact lintegral_congr hInner
    rw [hi,hBox,MI.orbit_integral o hg h11 h20 φ (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))]
    unfold MulticurveTopology.coefficient
    ac_rfl
  rw [wpProbability,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,hFirst]
  ac_rfl

include MI in
/-- Exact expectation bound at one original planar star orbit. The
normalization uses its ordinary unmarked count and hence composes
with existing cap-score first moments. This assertion does not
assume that the child screen and the choice of cap are independent.
The fibre bounds are needed only for almost every physical
waist length under the same disintegration. -/
theorem exists_original_one_orbit_bad_cap_mean_bound_ae (o : T.Orbit g n 1)
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc beta W0 hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) :
    ∃ F : ∀ p : ActualPoint A hc beta (T.cut o) W,
      PieceTuple (G:=G) (T.cut o) (actualLengths A hc beta (T.cut o) W p).val,
      PointwiseReindexedFamily A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F ∧
      ∀ (c : Fin (T.cut o).components) (E : ∀ x : PositiveLengths 1,
        Set (G.Moduli ((T.cut o).genus c) ((T.cut o).boundaryCount c) ((T.cut o).boundaryLengths x.val c)))
      (a : ℝ≥0∞), a ≠ ⊤ →
      Measurable (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E) →
      InvariantObservable W0 Slices (T.cut o) (T.cut_stable o)
        (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E) →
      (∀ᵐ x ∂positiveWaistWindowMeasure W,
        Nonempty (PieceTuple (G:=G) (T.cut o) x.val) →
        let μ := G.wpMeasure ((T.cut o).genus c) ((T.cut o).boundaryCount c) ((T.cut o).boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E x) ≤ a) →
      Measurable (trueShapeSum A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F
        (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E)) ∧
      (∫⁻ X, trueShapeSum A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F
        (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E) X ∂wpProbability G g n) ≤
      a * ∫⁻ X, T.orbitSum o (pantsWindowTest (fun _ => Icc 0 W)) X ∂wpProbability G g n := by
  obtain ⟨F,hF,hBound⟩ := exists_original_one_cut_bad_mean_bound_ae Slices (T.cut o) (T.cut_stable o)
    hg W beta hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)
  refine ⟨F,hF,?_⟩
  intro c E a ha hm hi hp
  obtain ⟨hM,hB⟩ := hBound c E (fun _ => a) measurable_const hm hi hp
  have hLaw := Classical.genuine_child_cut_disintegration
    A hc beta (T.cut o) W W0 Slices (T.cut_stable o) hg hLabels h11 h20
    (T.cut_connected o) (T.cut_euler o) F hF
  exact ⟨hM,hB.trans_eq (genuine_one_cut_constant_mean Slices T MI W beta o hg h11 h20 F hLaw a ha)⟩

include MI in
/-- Pointwise-fibre version of the original marked mean bound. -/
theorem exists_original_one_orbit_bad_cap_mean_bound (o : T.Orbit g n 1)
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc beta W0 hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) :
    ∃ F : ∀ p : ActualPoint A hc beta (T.cut o) W,
      PieceTuple (G:=G) (T.cut o) (actualLengths A hc beta (T.cut o) W p).val,
      PointwiseReindexedFamily A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F ∧
      ∀ (c : Fin (T.cut o).components) (E : ∀ x : PositiveLengths 1,
        Set (G.Moduli ((T.cut o).genus c) ((T.cut o).boundaryCount c) ((T.cut o).boundaryLengths x.val c)))
      (a : ℝ≥0∞), a ≠ ⊤ →
      Measurable (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E) →
      InvariantObservable W0 Slices (T.cut o) (T.cut_stable o)
        (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E) →
      (∀ x, MeasurableSet (E x)) →
      (∀ x : PositiveLengths 1, (∀ e, x.val e ≤ W) →
        let μ := G.wpMeasure ((T.cut o).genus c) ((T.cut o).boundaryCount c) ((T.cut o).boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E x) ≤ a) →
      Measurable (trueShapeSum A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F
        (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E)) ∧
      (∫⁻ X, trueShapeSum A hc beta (T.cut o) W W0 Slices (T.cut_stable o) F
        (badCutChildTest Slices (T.cut o) (T.cut_stable o) c E) X ∂wpProbability G g n) ≤
      a * ∫⁻ X, T.orbitSum o (pantsWindowTest (fun _ => Icc 0 W)) X ∂wpProbability G g n := by
  obtain ⟨F,hF,hBound⟩ := exists_original_one_orbit_bad_cap_mean_bound_ae Slices T MI W beta
    o hg hLabels h11 h20
  refine ⟨F,hF,?_⟩
  intro c E a ha hm hi _hE hp
  refine hBound c E a ha hm hi ?_
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow W)] with x hx
  exact fun _ => hp x hx


end WP.V5.DenseCapCount
