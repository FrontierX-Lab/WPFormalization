import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrdinaryScalarGridReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeGridRootCoordinates

/-! Joint Lebesgue density of the actual compact scalar bridge observed on any
finite positive grid, with prescribed physical endpoint heights. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Add the new interior height and the final gap minimum. -/
def appendOrdinaryBridgeGrid (n : ℕ) (q : OrdinaryBridgeClosedGrid n × (ℝ × ℝ)) :
    OrdinaryBridgeClosedGrid (n + 1) :=
  (Fin.snoc q.1.1 q.2.1, Fin.snoc q.1.2 q.2.2)

theorem measurePreserving_appendOrdinaryBridgeGrid (n : ℕ) :
    MeasurePreserving (appendOrdinaryBridgeGrid n) := by
  let a : ((V n × V (n + 1)) × (ℝ × ℝ)) ≃ᵐ V n × V (n + 1) × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc
  let b : ((V (n + 1) × ℝ) × ℝ) ≃ᵐ V (n + 1) × ℝ × ℝ :=
    MeasurableEquiv.prodAssoc
  let c : ((ℝ × V (n + 1)) × ℝ) ≃ᵐ ℝ × V (n + 1) × ℝ :=
    MeasurableEquiv.prodAssoc
  let d : ((V n × ℝ) × (V (n + 1) × ℝ)) ≃ᵐ V n × ℝ × (V (n + 1) × ℝ) :=
    MeasurableEquiv.prodAssoc
  have ha : MeasurePreserving a := volume_preserving_prodAssoc
  have hb : MeasurePreserving b := volume_preserving_prodAssoc
  have hc : MeasurePreserving c := volume_preserving_prodAssoc
  have hd : MeasurePreserving d := volume_preserving_prodAssoc
  have hs : MeasurePreserving (@Prod.swap (V (n + 1)) ℝ) := Measure.measurePreserving_swap
  have hMid := (MeasurePreserving.id (volume : Measure (V n))).prod
    (hc.comp ((hs.prod (MeasurePreserving.id (volume : Measure ℝ))).comp (hb.symm b)))
  have hReorder := (hd.symm d).comp (hMid.comp ha)
  have hSnoc (k : ℕ) : MeasurePreserving (fun p : V k × ℝ => (Fin.snoc p.1 p.2 : V (k + 1))) :=
    (measurePreserving_snoc k).comp Measure.measurePreserving_swap
  exact ((hSnoc n).prod (hSnoc (n + 1))).comp hReorder

/-- Add the prescribed initial and terminal heights to the genuine observations. -/
def attachOrdinaryBridgeGridEndpoints (n : ℕ) (x y : ℝ) (p : OrdinaryBridgeClosedGrid n) :
    RadialGridData (n + 1) := (x, Fin.snoc p.1 y, p.2)

theorem measurable_attachOrdinaryBridgeGridEndpoints (n : ℕ) (x y : ℝ) :
    Measurable (attachOrdinaryBridgeGridEndpoints n x y) := by
  refine measurable_const.prodMk ((measurable_pi_iff.mpr ?_).prodMk measurable_snd)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Measurable fun p : OrdinaryBridgeClosedGrid n => (Fin.snoc p.1 y : V (n+1))
        (Fin.last n)
    simp only [Fin.snoc_last]
    exact measurable_const
  · change Measurable fun p : OrdinaryBridgeClosedGrid n => (Fin.snoc p.1 y : V (n+1))
        j.castSucc
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Discard the deterministic initial and terminal heights of a fixed endpoint bridge. -/
def discardOrdinaryBridgeGridEndpoints (n : ℕ) (p : RadialGridData (n + 1)) :
    OrdinaryBridgeClosedGrid n := ((fun i => p.2.1 i.castSucc), p.2.2)

theorem measurable_discardOrdinaryBridgeGridEndpoints (n : ℕ) :
    Measurable (discardOrdinaryBridgeGridEndpoints n) :=
  (measurable_pi_iff.mpr fun i : Fin n =>
    (measurable_pi_apply i.castSucc).comp measurable_snd.fst).prodMk measurable_snd.snd

theorem discard_attachOrdinaryBridgeGridEndpoints (n : ℕ) (x y : ℝ)
    (p : OrdinaryBridgeClosedGrid n) :
    discardOrdinaryBridgeGridEndpoints n (attachOrdinaryBridgeGridEndpoints n x y p) = p := by
  apply Prod.ext
  · funext i
    change (Fin.snoc p.1 y : V (n + 1)) i.castSucc = p.1 i
    rw [Fin.snoc_castSucc]
  · rfl

private def signedGapFactor (T : ℝ≥0) (x y m : ℝ) : ℝ≥0∞ :=
  Set.indicator (Iio (min x y))
    (fun u => ENNReal.ofReal (contourGapDensity T (x + y - 2 * u))) m

private theorem measurable_signedGapFactor :
    Measurable (fun p : ℝ≥0 × ℝ × ℝ × ℝ => signedGapFactor p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E : Set (ℝ≥0 × ℝ × ℝ × ℝ) := {p | p.2.2.2 < min p.2.1 p.2.2.1}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_snd.snd.snd (measurable_snd.fst.min measurable_snd.snd.fst)
  have hD : Measurable (fun p : ℝ≥0 × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (contourGapDensity p.1 (p.2.1 + p.2.2.1 - 2 * p.2.2.2))) := by
    unfold contourGapDensity gaussianPDFReal
    fun_prop
  convert hD.indicator hE using 1
  funext p
  by_cases hp : p.2.2.2 < min p.2.1 p.2.2.1
  · rw [signedGapFactor, Set.indicator_of_mem (show p.2.2.2 ∈ Iio _ from hp),
      Set.indicator_of_mem (show p ∈ E from hp)]
  · rw [signedGapFactor, Set.indicator_of_notMem (show p.2.2.2 ∉ Iio _ from hp),
      Set.indicator_of_notMem (show p ∉ E from hp)]

/-- The actual signed grid density, with every gap minimum strictly below its endpoints. -/
def ordinaryBridgeGridWeight : (n : ℕ) → (Fin (n + 1) → ℝ≥0) → ℝ → ℝ →
    OrdinaryBridgeClosedGrid n → ℝ≥0∞
  | 0, Δ, x, y, p => signedGapFactor (Δ 0) x y (p.2 0)
  | n + 1, Δ, x, y, p =>
    let z := p.1 (Fin.last n)
    ordinaryBridgeGridWeight n (fun i => Δ i.castSucc) x z
        ((fun i => p.1 i.castSucc), fun i => p.2 i.castSucc) *
      signedGapFactor (Δ (Fin.last (n + 1))) z y (p.2 (Fin.last (n + 1)))

theorem measurable_ordinaryBridgeGridWeight (n : ℕ) :
    Measurable (fun q : (Fin (n + 1) → ℝ≥0) × ℝ × ℝ × OrdinaryBridgeClosedGrid n =>
      ordinaryBridgeGridWeight n q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  induction n with
  | zero =>
    change Measurable (fun q : (Fin 1 → ℝ≥0) × ℝ × ℝ × OrdinaryBridgeClosedGrid 0 =>
      signedGapFactor (q.1 0) q.2.1 q.2.2.1 (q.2.2.2.2 0))
    let g (q : (Fin 1 → ℝ≥0) × ℝ × ℝ × OrdinaryBridgeClosedGrid 0) : ℝ≥0 × ℝ × ℝ × ℝ :=
      (q.1 0, q.2.1, q.2.2.1, q.2.2.2.2 0)
    have hg : Measurable g :=
      ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
          ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd.snd.snd.snd)))
    exact measurable_signedGapFactor.comp hg
  | succ n ih =>
    have hd : Measurable (fun q : (Fin (n + 2) → ℝ≥0) × ℝ × ℝ × OrdinaryBridgeClosedGrid (n+1) =>
        fun i : Fin (n + 1) => q.1 i.castSucc) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.castSucc).comp measurable_fst
    have hz := (measurable_pi_apply (Fin.last n)).comp
      (measurable_snd.snd.snd.fst : Measurable (fun q :
        (Fin (n + 2) → ℝ≥0) × ℝ × ℝ × OrdinaryBridgeClosedGrid (n + 1) => q.2.2.2.1))
    have hp : Measurable (fun q : (Fin (n + 2) → ℝ≥0) × ℝ × ℝ × OrdinaryBridgeClosedGrid (n+1) =>
        ((fun i : Fin n => q.2.2.2.1 i.castSucc), fun i : Fin (n + 1) => q.2.2.2.2 i.castSucc)) :=
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.castSucc).comp
        measurable_snd.snd.snd.fst).prodMk
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.castSucc).comp
        measurable_snd.snd.snd.snd)
    exact (ih.comp (hd.prodMk (measurable_snd.fst.prodMk (hz.prodMk hp)))).mul
      (measurable_signedGapFactor.comp
        (((measurable_pi_apply (Fin.last (n+1))).comp measurable_fst).prodMk
          (hz.prodMk (measurable_snd.snd.fst.prodMk
            ((measurable_pi_apply (Fin.last (n+1))).comp measurable_snd.snd.snd.snd)))))

theorem ordinaryBridgeGridWeight_append (n : ℕ) (Δ : Fin (n + 2) → ℝ≥0)
    (x y : ℝ) (p : OrdinaryBridgeClosedGrid n) (z m : ℝ) :
    ordinaryBridgeGridWeight (n + 1) Δ x y (appendOrdinaryBridgeGrid n (p, z, m)) =
      ordinaryBridgeGridWeight n (fun i => Δ i.castSucc) x z p *
        signedGapFactor (Δ (Fin.last (n + 1))) z y m := by
  rw [ordinaryBridgeGridWeight]
  simp only [appendOrdinaryBridgeGrid, Fin.snoc_last, Fin.snoc_castSucc]

private theorem attachOrdinaryBridgeGridEndpoints_append (n : ℕ) (x y z m : ℝ)
    (p : OrdinaryBridgeClosedGrid n) :
    attachOrdinaryBridgeGridEndpoints (n + 1) x y (appendOrdinaryBridgeGrid n (p, z, m)) =
      appendRadialGridGap (n + 1) (attachOrdinaryBridgeGridEndpoints n x z p, y, m) := rfl

private theorem measurable_scalarGridLastGapTest (n : ℕ) (T : ℝ≥0) (x y : ℝ)
    (F : RadialGridData (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (scalarGridLastGap n T x y F) := by
  have hd : Measurable (fun t : RadialGridData n × ℝ => signedGapFactor T x y t.2) :=
    measurable_signedGapFactor.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hA : Measurable (fun t : RadialGridData n × ℝ =>
      appendRadialGridGap n (t.1, y, t.2)) :=
    (measurePreserving_appendRadialGridGap n).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h := (hd.mul (hF.comp hA)).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert h using 1
  funext p
  unfold scalarGridLastGap
  rw [← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun m => ?_
  change (Iio (min x y)).indicator (fun u => ENNReal.ofReal (contourGapDensity T (x + y - 2*u)) *
    F (appendRadialGridGap n (p, y, u))) m = signedGapFactor T x y m *
      F (appendRadialGridGap n (p, y, m))
  by_cases hm : m ∈ Iio (min x y)
  · rw [Set.indicator_of_mem hm, signedGapFactor, Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, signedGapFactor, Set.indicator_of_notMem hm, zero_mul]

set_option maxHeartbeats 1200000 in
-- The induction rewrites both dependent grid dimensions through the product measure.
/-- The iterated physical seam law is exactly a product Lebesgue density on the original
interior heights and the original signed minima, with both endpoint heights fixed. -/
theorem scalarBridgeGridDensity_joint (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (x y : ℝ) (F : RadialGridData (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    scalarBridgeGridDensity n Δ x y F =
      ∫⁻ p, ordinaryBridgeGridWeight n Δ x y p * F (attachOrdinaryBridgeGridEndpoints n x y p) := by
  induction n generalizing x y with
  | zero =>
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ × (Fin 0 → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℝ) 0
    have hs : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    have hZero : MeasurePreserving
        (fun m : ℝ => (((fun i : Fin 0 => Fin.elim0 i), (fun _ : Fin 1 => m)) :
          OrdinaryBridgeClosedGrid 0)) := by
      let o : V 0 := fun i => Fin.elim0 i
      have ho : (volume : Measure (V 0)) = Measure.dirac o := Measure.volume_pi_eq_dirac o
      have hRight : MeasurePreserving (fun m : ℝ => (m, o)) := by
        refine ⟨measurable_id.prodMk measurable_const, ?_⟩
        change _ = volume.prod (volume : Measure (V 0))
        rw [ho, Measure.prod_dirac]
      have hLeft : MeasurePreserving (fun m : V 1 => (o, m)) := by
        refine ⟨measurable_const.prodMk measurable_id, ?_⟩
        change _ = (volume : Measure (V 0)).prod volume
        rw [ho, Measure.dirac_prod]
      have hNonEmpty : MeasurePreserving (fun m : ℝ => (fun _ : Fin 1 => m)) := by
        convert (hs.symm e).comp hRight using 1
        funext m i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        change m = @Fin.insertNth 0 (fun _ : Fin 1 => ℝ) 0 m o 0
        rw [Fin.insertNth_apply_same]
      exact hLeft.comp hNonEmpty
    have hTest : Measurable (fun p : OrdinaryBridgeClosedGrid 0 =>
        ordinaryBridgeGridWeight 0 Δ x y p * F (attachOrdinaryBridgeGridEndpoints 0 x y p)) :=
      (measurable_ordinaryBridgeGridWeight 0 |>.comp (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
        (hF.comp (measurable_attachOrdinaryBridgeGridEndpoints 0 x y))
    rw [← hZero.lintegral_comp hTest]
    change scalarGridLastGap 0 (Δ 0) x y F (firstRadialGridData x) = _
    unfold scalarGridLastGap
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun m => ?_
    have hp : attachOrdinaryBridgeGridEndpoints 0 x y
        ((fun i : Fin 0 => Fin.elim0 i), fun _ => m) =
          appendRadialGridGap 0 (firstRadialGridData x, y, m) := by
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> funext i
        all_goals
          have hi : i = 0 := Fin.ext (by have hv := i.isLt; omega)
          subst i
          rfl
    change (Iio (min x y)).indicator (fun u =>
      ENNReal.ofReal (contourGapDensity (Δ 0) (x + y - 2 * u)) *
        F (appendRadialGridGap 0 (firstRadialGridData x, y, u))) m =
        signedGapFactor (Δ 0) x y m * F _
    rw [hp]
    by_cases hm : m < min x y <;> simp [signedGapFactor, Set.indicator, hm]
  | succ n ih =>
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    let t := Δ (Fin.last (n + 1))
    let I (p : OrdinaryBridgeClosedGrid (n + 1)) :=
      ordinaryBridgeGridWeight (n + 1) Δ x y p * F (attachOrdinaryBridgeGridEndpoints (n + 1) x y p)
    have hI : Measurable I :=
      ((measurable_ordinaryBridgeGridWeight (n+1)).comp (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
        (hF.comp (measurable_attachOrdinaryBridgeGridEndpoints _ _ _))
    change (∫⁻ z, scalarBridgeGridDensity n d x z (scalarGridLastGap (n + 1) t z y F)) =
      ∫⁻ p, I p
    rw [← (measurePreserving_appendOrdinaryBridgeGrid n).lintegral_comp hI]
    let A (q : ℝ × OrdinaryBridgeClosedGrid n × ℝ) :=
      I (appendOrdinaryBridgeGrid n (q.2.1, q.1, q.2.2))
    have hA : Measurable A := hI.comp
      ((measurePreserving_appendOrdinaryBridgeGrid n).measurable.comp
        (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))
    have hOuter : Measurable (fun a : OrdinaryBridgeClosedGrid n × (ℝ × ℝ) =>
        I (appendOrdinaryBridgeGrid n a)) :=
      hI.comp (measurePreserving_appendOrdinaryBridgeGrid n).measurable
    change _ = ∫⁻ a, I (appendOrdinaryBridgeGrid n a)
      ∂((volume : Measure (OrdinaryBridgeClosedGrid n)).prod (volume : Measure (ℝ × ℝ)))
    rw [lintegral_prod _ hOuter.aemeasurable]
    have hInner (p : OrdinaryBridgeClosedGrid n) :
        Measurable (fun a : ℝ × ℝ => I (appendOrdinaryBridgeGrid n (p, a))) :=
      hOuter.comp measurable_prodMk_left
    have hSplit : (∫⁻ p : OrdinaryBridgeClosedGrid n,
        ∫⁻ a : ℝ × ℝ, I (appendOrdinaryBridgeGrid n (p, a))) =
        ∫⁻ p, ∫⁻ z, ∫⁻ m, A (z, p, m) := by
      refine lintegral_congr fun p => ?_
      change (∫⁻ a, I (appendOrdinaryBridgeGrid n (p, a))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
      exact lintegral_prod _ (hInner p).aemeasurable
    rw [hSplit]
    have hA' : Measurable (fun w : ℝ × OrdinaryBridgeClosedGrid n => ∫⁻ m, A (w.1, w.2, m)) :=
      (hA.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
    have hSwap : Measurable (fun w : OrdinaryBridgeClosedGrid n × ℝ =>
        ∫⁻ m, A (w.2, w.1, m)) := hA'.comp measurable_swap
    rw [lintegral_lintegral_swap hSwap.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [ih d x z _ (measurable_scalarGridLastGapTest (n+1) t z y F hF)]
    refine lintegral_congr fun p => ?_
    unfold scalarGridLastGap
    rw [← lintegral_indicator measurableSet_Iio]
    have hTest : Measurable (fun m : ℝ =>
        (Iio (min z y)).indicator (fun u =>
          ENNReal.ofReal (contourGapDensity t (z + y - 2 * u)) *
            F (appendRadialGridGap (n + 1)
              (attachOrdinaryBridgeGridEndpoints n x z p, y, u))) m) := by
      apply Measurable.indicator _ measurableSet_Iio
      have hD : Measurable (fun u : ℝ => ENNReal.ofReal (contourGapDensity t (z + y - 2 * u))) := by
        unfold contourGapDensity gaussianPDFReal
        fun_prop
      exact hD.mul (hF.comp ((measurePreserving_appendRadialGridGap (n + 1)).measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    change ordinaryBridgeGridWeight n d x z p * (∫⁻ m,
      (Iio (min z y)).indicator (fun u =>
        ENNReal.ofReal (contourGapDensity t (z + y - 2 * u)) *
          F (appendRadialGridGap (n + 1)
            (attachOrdinaryBridgeGridEndpoints n x z p, y, u))) m) =
      ∫⁻ m, A (z, p, m)
    rw [← lintegral_const_mul _ hTest]
    apply lintegral_congr
    intro m
    unfold A I
    rw [ordinaryBridgeGridWeight_append, attachOrdinaryBridgeGridEndpoints_append, mul_assoc]
    by_cases hm : m ∈ Iio (min z y)
    · rw [Set.indicator_of_mem hm, signedGapFactor, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, signedGapFactor, Set.indicator_of_notMem hm, zero_mul,
        mul_zero]

/-- The genuine fixed-grid law, directly on Lebesgue coordinates of the interior
heights and signed minima with both endpoints held fixed. -/
theorem original_ordinaryScalarBridge_finiteGrid_joint_lintegral (n : ℕ)
    (Δ : Fin (n + 1) → ℝ≥0) (hΔ : ∀ i, 0 < Δ i)
    (x y : ℝ) (F : OrdinaryBridgeClosedGrid n → ℝ≥0∞) (hF : Measurable F) :
    gaussianPDF x (scalarGridDuration n Δ) y *
      (∫⁻ p, F (discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p))
        ∂WP.Probability.Wiener.ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) x y) =
      ∫⁻ p, ordinaryBridgeGridWeight n Δ x y p * F p := by
  let G := F ∘ discardOrdinaryBridgeGridEndpoints n
  have hG : Measurable G := hF.comp (measurable_discardOrdinaryBridgeGridEndpoints n)
  change gaussianPDF x (scalarGridDuration n Δ) y *
      (∫⁻ p, G (readScalarBridgeGrid n Δ p)
        ∂WP.Probability.Wiener.ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) x y) = _
  rw [original_ordinaryScalarBridge_finiteGrid_lintegral n Δ hΔ x y G hG,
    scalarBridgeGridDensity_joint n Δ x y G hG]
  exact lintegral_congr fun p => by
    rw [show G (attachOrdinaryBridgeGridEndpoints n x y p) = F p from
      congrArg F (discard_attachOrdinaryBridgeGridEndpoints n x y p)]

end WP.V5.Brownian.MeasuredReroot
