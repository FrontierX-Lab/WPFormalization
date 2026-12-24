import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer

/-! Marked Campbell upper bound for the actual one-cut catalogue in
(P.3). Conditional integration on a physical child piece comes from the
existing full invariant cut-moduli disintegration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  {n : ℕ} (D : MulticurveCutData n 1) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- A screen tests only the genuine selected component and the actual
cut length. The child has the original joint WP length face. -/
def badCutChildTest (c : Fin D.components)
    (E : ∀ x : PositiveLengths 1,
      Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)))
    (t : CutModuli (W0:=W0) (D:=D) Slices st) : ℝ≥0∞ :=
  (E t.1).indicator (fun _ => 1) (t.2 c)

include st in
private theorem bad_child_pi_bound (x : PositiveLengths 1) (c : Fin D.components)
    (E : Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)))
    (hE : MeasurableSet E) (a : ℝ≥0∞)
    (hProbability :
      let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
      (μ univ)⁻¹ * μ E ≤ a) :
    (∫⁻ Y : PieceTuple (G:=G) D x.val, E.indicator (fun _=>1) (Y c)
      ∂pieceWP (G:=G) D x.val) ≤
    ∫⁻ (_ : PieceTuple (G:=G) D x.val), a ∂pieceWP (G:=G) D x.val := by
  classical
  let μ i := G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)
  let : ∀ i, IsFiniteMeasure (μ i) := fun i => ⟨lt_top_iff_ne_top.mpr
    (G.finite_volume _ _ _ (st i) (cutLengthFace D x i).nonnegative)⟩
  let ev : PieceTuple (G:=G) D x.val →
      G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) := fun Y => Y c
  let Ce := ev ⁻¹' E
  have hev : Measurable ev := measurable_pi_apply c
  have hCe : MeasurableSet Ce := hev hE
  have hInt : (fun Y : PieceTuple (G:=G) D x.val => E.indicator (fun _ => (1:ℝ≥0∞)) (Y c)) =
      Ce.indicator (fun _ => 1) := by
    funext Y
    by_cases hy : Y c ∈ E
    · have h : Y ∈ Ce := hy
      simp only [indicator_of_mem hy,indicator_of_mem h]
    · have h : Y ∉ Ce := hy
      simp only [indicator_of_notMem hy,indicator_of_notMem h]
  have hComp : μ c E ≤ a * μ c univ := by
    by_cases h0 : μ c univ=0
    · have h' := Measure.measure_univ_eq_zero.mp h0
      simp [h']
    · exact ((ENNReal.inv_mul_le_iff h0 (measure_ne_top _ _)).mp hProbability).trans_eq (mul_comm _ _)
  have hEval : (Measure.pi μ) Ce =
      (∏ i ∈ Finset.univ.erase c, μ i univ) * μ c E := by
    rw [←Measure.map_apply hev hE]
    change Measure.map (Function.eval c) (Measure.pi μ) E = _
    rw [Measure.pi_map_eval,Measure.smul_apply,smul_eq_mul]
  rw [hInt,lintegral_indicator hCe,lintegral_const,lintegral_const,Measure.restrict_apply_univ,
    one_mul]
  change (Measure.pi μ) Ce ≤ a * (Measure.pi μ) univ
  rw [hEval,Measure.pi_univ,←Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
  exact (mul_le_mul' le_rfl hComp).trans_eq (by ac_rfl)

/-- A joint Borel cutoff test has Borel sections at every physical
length where the tuple fibre is inhabited. Holding the other child
pieces fixed gives a measurable section of the actual disintegration. -/
theorem measurable_bad_cut_child_section (c : Fin D.components)
    (E : ∀ x : PositiveLengths 1,
      Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)))
    (hE : Measurable (badCutChildTest Slices D st c E))
    (x : PositiveLengths 1) (base : PieceTuple (G:=G) D x.val) :
    MeasurableSet (E x) := by
  classical
  let embed (z : G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) :
      CutModuli (W0 := W0) (D := D) Slices st := ⟨x,Function.update base c z⟩
  have hm : Measurable embed := by
    apply measurable_comap_iff.mpr
    change Measurable (fun z =>
      (x.val,fun i : Fin D.components => moduliSlice (pieceReference W0 D st i)
        (cutLengthFace D x i) (((Slices.typeSource _ _ (st i)).toOriginal _
          (cutLengthFace D x i).nonnegative).symm (Function.update base c z i))))
    refine measurable_const.prodMk (measurable_pi_iff.mpr ?_)
    intro i
    exact ((measurable_moduliSlice (pieceReference W0 D st i) (cutLengthFace D x i)).comp
      ((Slices.typeSource _ _ (st i)).toOriginal _ (cutLengthFace D x i).nonnegative).symm.measurable).comp
      ((measurable_pi_apply i).comp (measurable_update base))
  have hB : MeasurableSet ((badCutChildTest Slices D st c E ∘ embed) ⁻¹' Ioi (0:ℝ≥0∞)) :=
    (hE.comp hm) measurableSet_Ioi
  convert hB using 1
  ext z
  change z ∈ E x ↔ 0 < badCutChildTest Slices D st c E (embed z)
  by_cases hz : z ∈ E x <;> simp [badCutChildTest,embed,hz]

/-- The edge-counting disintegration uses original Lebesgue length
on this physical half-open waist window. -/
def positiveWaistWindowMeasure (W : ℝ) : Measure (PositiveLengths 1) :=
  positiveLengthMeasure.restrict {x | ∀ e, x.val e ≤ W}

theorem measurableSet_positiveWaistWindow (W : ℝ) :
    MeasurableSet {x : PositiveLengths 1 | ∀ e, x.val e ≤ W} := by
  have he : {x : PositiveLengths 1 | ∀ e, x.val e ≤ W} =
      {x : PositiveLengths 1 | x.val 0 ≤ W} := by
    ext x
    exact ⟨fun h => h 0, fun h e => (Subsingleton.elim (0:Fin 1) e) ▸ h⟩
  rw [he]
  exact measurableSet_le ((measurable_pi_apply (0:Fin 1)).comp measurable_subtype_coe) measurable_const

/-- A measurable invariant child error of conditional WP measure zero
cannot occur on any sampled genuine cut from the same family. -/
theorem original_bad_cut_shape_ae_zero
    {g : ℕ} (hg : WP.Stable g n) (W : ℝ)
    (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c,D.genus c)+1+1=g+D.components)
    (F : ∀ p : ActualPoint A hc β D W,
      PieceTuple (G:=G) D (actualLengths A hc β D W p).val)
    (hF : PointwiseReindexedFamily A hc β D W W0 Slices st F)
    (c : Fin D.components)
    (E : ∀ x : PositiveLengths 1, Set (G.Moduli (D.genus c) (D.boundaryCount c)
      (D.boundaryLengths x.val c)))
    (hE : Measurable (badCutChildTest Slices D st c E))
    (hInv : InvariantObservable W0 Slices D st (badCutChildTest Slices D st c E))
    (hNull : ∀ᵐ x ∂positiveWaistWindowMeasure W,
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) (E x) = 0) :
    trueShapeSum A hc β D W W0 Slices st F (badCutChildTest Slices D st c E) =ᵐ[wpProbability G g n] 0 := by
  classical
  have hLaw := Classical.genuine_child_cut_disintegration A hc β D W W0 Slices st hg
    hLabels h11 h20 hConnected hEuler F hF
  obtain ⟨hM,_,hEqual⟩ := hLaw (badCutChildTest Slices D st c E) hE hInv
  apply (lintegral_eq_zero_iff' hM.aemeasurable).mp
  rw [wpProbability,lintegral_smul_measure,hEqual]
  have hInner : (∫⁻ x : PositiveLengths 1,
      (∫⁻ Y : PieceTuple (G:=G) D x.val, badCutChildTest Slices D st c E ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val) * ∏ e, ENNReal.ofReal (x.val e) ∂positiveWaistWindowMeasure W) = 0 := by
    apply (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hNull] with x hx
    have hChild : (∫⁻ Y : PieceTuple (G:=G) D x.val, badCutChildTest Slices D st c E ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val) = 0 := by
      by_cases hTuple : Nonempty (PieceTuple (G:=G) D x.val)
      · obtain ⟨p⟩ := hTuple
        apply nonpos_iff_eq_zero.mp
        simpa only [badCutChildTest,lintegral_zero] using bad_child_pi_bound D st x c (E x)
          (measurable_bad_cut_child_section Slices D st c E hE x p) 0 (by simp [hx])
      · let : IsEmpty (PieceTuple (G:=G) D x.val) := not_nonempty_iff.mp hTuple
        simp
    rw [hChild,zero_mul]
  change _ • (_ * (∫⁻ x : PositiveLengths 1,
    (∫⁻ Y : PieceTuple (G:=G) D x.val, badCutChildTest Slices D st c E ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val) * ∏ e, ENNReal.ofReal (x.val e) ∂positiveWaistWindowMeasure W)) = 0
  rw [hInner,mul_zero,smul_zero]

/-- On the actual marked cut catalogue, each child bad-test mean is
bounded by the length-weighted unmarked mean with the same descriptor.
The same cut family serves all tests. The remaining screen conditions
are Borel measurability, physical relabelling invariance and the bad
probability for almost every original physical waist length. -/
theorem exists_original_one_cut_bad_mean_bound_ae
    {g : ℕ} (hg : WP.Stable g n) (W : ℝ)
    (beta : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc beta W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c,D.genus c)+1+1=g+D.components) :
    ∃ F : ∀ p : ActualPoint A hc beta D W,
      PieceTuple (G:=G) D (actualLengths A hc beta D W p).val,
      PointwiseReindexedFamily A hc beta D W W0 Slices st F ∧
      ∀ (c : Fin D.components) (E : ∀ x : PositiveLengths 1,
        Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)))
      (a : (Fin 1 → ℝ) → ℝ≥0∞), Measurable a →
      Measurable (badCutChildTest Slices D st c E) →
      InvariantObservable W0 Slices D st (badCutChildTest Slices D st c E) →
      (∀ᵐ x ∂positiveWaistWindowMeasure W,
        Nonempty (PieceTuple (G:=G) D x.val) →
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E x) ≤ a x.val) →
      Measurable (trueShapeSum A hc beta D W W0 Slices st F (badCutChildTest Slices D st c E)) ∧
      (∫⁻ X, trueShapeSum A hc beta D W W0 Slices st F (badCutChildTest Slices D st c E) X
        ∂wpProbability G g n) ≤
      ∫⁻ X, trueShapeSum A hc beta D W W0 Slices st F (fun t => a t.1.val) X
        ∂wpProbability G g n := by
  obtain ⟨F,hF,hLaw⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hc W0 Slices D W beta st hg hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro c E a ha hBad hInv hP
  let bad := badCutChildTest Slices D st c E
  let aTest : CutModuli (W0:=W0) (D:=D) Slices st → ℝ≥0∞ := fun t => a t.1.val
  have haM : Measurable aTest := by
    have hm : Measurable (cutModuliToTotal W0 Slices D st) := comap_measurable _
    exact ha.comp (measurable_fst.comp hm)
  have haI : InvariantObservable W0 Slices D st aTest := fun _ _ h => congrArg a h.1
  obtain ⟨hCount,_,hBadLaw⟩ := hLaw bad hBad hInv
  obtain ⟨_,_,hLengthLaw⟩ := hLaw aTest haM haI
  refine ⟨hCount,?_⟩
  unfold wpProbability
  rw [lintegral_smul_measure,lintegral_smul_measure,hBadLaw,hLengthLaw]
  apply mul_le_mul' le_rfl
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  change ∀ᵐ x ∂positiveWaistWindowMeasure W, _
  filter_upwards [hP] with x hx
  apply mul_le_mul' _ le_rfl
  by_cases hNonempty : Nonempty (PieceTuple (G:=G) D x.val)
  · obtain ⟨base⟩ := hNonempty
    exact bad_child_pi_bound D st x c (E x)
      (measurable_bad_cut_child_section Slices D st c E hBad x base) (a x.val) (hx ⟨base⟩)
  · rw [@Measure.eq_zero_of_isEmpty _ _ (not_nonempty_iff.mp hNonempty) (pieceWP (G:=G) D x.val)]
    simp


/-- Pointwise-fibre version of the same marked Campbell bound. -/
theorem exists_original_one_cut_bad_mean_bound
    {g : ℕ} (hg : WP.Stable g n) (W : ℝ)
    (beta : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc beta W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c,D.genus c)+1+1=g+D.components) :
    ∃ F : ∀ p : ActualPoint A hc beta D W,
      PieceTuple (G:=G) D (actualLengths A hc beta D W p).val,
      PointwiseReindexedFamily A hc beta D W W0 Slices st F ∧
      ∀ (c : Fin D.components) (E : ∀ x : PositiveLengths 1,
        Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)))
      (a : (Fin 1 → ℝ) → ℝ≥0∞), Measurable a →
      Measurable (badCutChildTest Slices D st c E) →
      InvariantObservable W0 Slices D st (badCutChildTest Slices D st c E) →
      (∀ x, MeasurableSet (E x)) →
      (∀ x : PositiveLengths 1, (∀ e, x.val e ≤ W) →
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E x) ≤ a x.val) →
      Measurable (trueShapeSum A hc beta D W W0 Slices st F (badCutChildTest Slices D st c E)) ∧
      (∫⁻ X, trueShapeSum A hc beta D W W0 Slices st F (badCutChildTest Slices D st c E) X
        ∂wpProbability G g n) ≤
      ∫⁻ X, trueShapeSum A hc beta D W W0 Slices st F (fun t => a t.1.val) X
        ∂wpProbability G g n := by
  obtain ⟨F,hF,hBound⟩ := exists_original_one_cut_bad_mean_bound_ae Slices D st hg W beta
    hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro c E a ha hm hi _hE hP
  refine hBound c E a ha hm hi ?_
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow W)] with x hx
  exact fun _ => hP x hx

end WP.V5.DenseCapCount
