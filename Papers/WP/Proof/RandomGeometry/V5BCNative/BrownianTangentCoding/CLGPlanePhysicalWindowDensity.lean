import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPlaneTailDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerCanonical
import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix

/-! The physical plane triplet consists of the two original radial path
windows and the minimum on the two exterior tails of the same sample. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory WP.Probability.Wiener WithLp
open scoped NNReal ENNReal Topology

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Brownian.Classical

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw
private abbrev Window (a : ℝ≥0) := C(Icc (0 : ℝ) (a : ℝ), ℝ)

private def clgPlaneWindowTime (a : ℝ≥0) : C(Icc (0 : ℝ) (a : ℝ), Iic a) :=
  ⟨fun x => ⟨x.val.toNNReal, mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr x.property.2)⟩,
    (continuous_real_toNNReal.comp continuous_subtype_val).subtype_mk _⟩

private def clgPlaneHistoryWindow (a : ℝ≥0) (X : RadialWienerHistory a) : Window a :=
  (historyRadialReadout a X).comp (clgPlaneWindowTime a)

private theorem measurable_clgPlaneHistoryWindow (a : ℝ≥0) :
    Measurable (clgPlaneHistoryWindow a) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (clgPlaneWindowTime a t)).comp
    (measurable_historyRadialReadout a)

private def clgPlaneHistory (a : ℝ≥0) (B : Ω) : RadialWienerHistory a := fun i => wienerPast a (B i)

private theorem measurable_clgPlaneHistory (a : ℝ≥0) : Measurable (clgPlaneHistory a) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerPast a).comp (measurable_pi_apply i)

/-- The original anchored radial Wiener path on the full physical end window. -/
def clgRadialWienerWindow (a : ℝ≥0) (B : Ω) : C(Icc (0 : ℝ) (a : ℝ), ℝ) :=
  clgPlaneHistoryWindow a (clgPlaneHistory a B)

theorem measurable_clgRadialWienerWindow (a : ℝ≥0) : Measurable (clgRadialWienerWindow a) :=
  (measurable_clgPlaneHistoryWindow a).comp (measurable_clgPlaneHistory a)

theorem clgRadialWienerWindow_apply (a : ℝ≥0) (B : Ω) (t : Icc (0 : ℝ) (a : ℝ)) :
    clgRadialWienerWindow a B t = radialWiener B t.val.toNNReal := rfl

/-- The endpoint measured at the far end of an observed physical window. -/
def clgWindowFinalHeight (a : ℝ≥0) (w : C(Icc (0 : ℝ) (a : ℝ), ℝ)) : ℝ :=
  w ⟨(a : ℝ), mem_Icc.mpr ⟨a.prop, le_rfl⟩⟩

private theorem measurable_clgWindowFinalHeight (a : ℝ≥0) : Measurable (clgWindowFinalHeight a) :=
  ContinuousMap.measurable_eval _

private theorem clgPlaneHistoryWindow_finalHeight (a : ℝ≥0) (X : RadialWienerHistory a) :
    clgWindowFinalHeight a (clgPlaneHistoryWindow a X) = ‖radialWienerPastEndpoint 0 a X‖ := by
  let t : Icc (0 : ℝ) (a : ℝ) := ⟨(a : ℝ), mem_Icc.mpr ⟨a.prop, le_rfl⟩⟩
  let q : Iic a := ⟨a, mem_Iic.mpr le_rfl⟩
  have ht : clgPlaneWindowTime a t = q := by
    apply Subtype.ext
    change (a : ℝ).toNNReal = a
    simp
  change historyRadialReadout a X (clgPlaneWindowTime a t) = _
  rw [ht]
  let v : EuclideanSpace ℝ (Fin 3) := toLp 2 (fun i => X i q - X i ⟨0,mem_Iic.mpr zero_le⟩)
  change ‖v‖ = ‖(0 : EuclideanSpace ℝ (Fin 3)) + v‖
  rw [zero_add]

/-- Conditional Lebesgue density of the actual exterior minimum at heights
`x` and `y`. The two one-sided tail minima are uniform on their intervals. -/
def clgPlaneExteriorMinimumDensity (x y z : ℝ) : ℝ≥0∞ :=
  (Ioo 0 (min x y)).indicator (fun w => ENNReal.ofReal ((x + y - 2*w)/(x*y))) z

private theorem measurable_clgPlaneExteriorMinimumDensity {X : Type*} [MeasurableSpace X]
    {x y z : X → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun p => clgPlaneExteriorMinimumDensity (x p) (y p) (z p)) := by
  let S : Set X := {p | 0 < z p ∧ z p < min (x p) (y p)}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const hz).inter (measurableSet_lt hz (hx.min hy))
  let f (p : X) := ENNReal.ofReal ((x p + y p - 2*z p)/(x p*y p))
  have hf : Measurable f := (((hx.add hy).sub (measurable_const.mul hz)).div (hx.mul hy)).ennreal_ofReal
  have hEq : (fun p => clgPlaneExteriorMinimumDensity (x p) (y p) (z p)) = S.indicator f := by
    funext p
    by_cases hp : p ∈ S
    · have hp' : z p ∈ Ioo 0 (min (x p) (y p)) := hp
      simp only [clgPlaneExteriorMinimumDensity, indicator_of_mem hp', indicator_of_mem hp, f]
    · have hp' : z p ∉ Ioo 0 (min (x p) (y p)) := hp
      simp only [clgPlaneExteriorMinimumDensity, indicator_of_notMem hp', indicator_of_notMem hp]
  rw [hEq]
  exact hf.indicator hS

private def clgExteriorTimes (a b : ℝ≥0) : Set ℝ := Iic (-(b : ℝ)) ∪ Ici (a : ℝ)

-- This extends the measurable real-valued readout off the source carrier.
-- The maximum changes no value on the two actual nonnegative path laws.
private def clgRawExteriorMinimum (a b : ℝ≥0) (e : C(ℝ, ℝ)) : ℝ :=
  sInf ((fun t => max (e t) 0) '' clgExteriorTimes a b)

private theorem clgRawExteriorMinimum_eq (a b : ℝ≥0) (e : C(ℝ, ℝ)) (h : ∀ t, 0 ≤ e t) :
    clgRawExteriorMinimum a b e = sInf (e '' clgExteriorTimes a b) := by
  unfold clgRawExteriorMinimum
  rw [show (fun t => max (e t) 0) = (e : ℝ → ℝ) from funext fun t => max_eq_left (h t)]

private theorem measurable_clgRawExteriorMinimum (a b : ℝ≥0) : Measurable (clgRawExteriorMinimum a b) := by
  apply measurable_of_Iio
  intro z
  let V := clgExteriorTimes a b
  let D : Set C(ℝ, ℝ) := ⋂ t : V, {e | z ≤ max (e t.val) 0}
  have hD : MeasurableSet D := (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hV : (a : ℝ) ∈ V := Or.inr (mem_Ici.mpr le_rfl)
  have hEq : clgRawExteriorMinimum a b ⁻¹' Iio z = Dᶜ := by
    ext e
    have hSet : ((fun t => max (e t) 0) '' V).Nonempty := ⟨max (e a) 0, a, hV, rfl⟩
    have hBound : BddBelow ((fun t => max (e t) 0) '' V) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      exact le_max_right _ _
    have hc : z ≤ clgRawExteriorMinimum a b e ↔ ∀ t : V, z ≤ max (e t.val) 0 := by
      refine ⟨fun h t => h.trans (csInf_le hBound ⟨t.val, t.property, rfl⟩), ?_⟩
      intro h
      apply le_csInf hSet
      rintro _ ⟨t, ht, rfl⟩
      exact h ⟨t, ht⟩
    simp only [mem_preimage, mem_Iio, mem_compl_iff, D, mem_iInter, mem_ofPred_eq, ← hc, not_le]
  rw [hEq]
  exact hD.compl

private def clgRawPlaneTriplet (a b : ℝ≥0) (e : C(ℝ, ℝ)) : CLGLifetimeTriplet (a : ℝ) (b : ℝ) :=
  (e.comp ⟨Subtype.val, continuous_subtype_val⟩,
    e.comp ⟨fun t => -(t : ℝ), continuous_subtype_val.neg⟩,
    clgRawExteriorMinimum a b e)

private theorem measurable_clgRawPlaneTriplet (a b : ℝ≥0) : Measurable (clgRawPlaneTriplet a b) := by
  have hL : Measurable (fun e : C(ℝ, ℝ) => (e.comp ⟨Subtype.val, continuous_subtype_val⟩ : Window a)) :=
    ContinuousMap.measurable_iff_eval.mpr (fun t => ContinuousMap.measurable_eval (t : ℝ))
  have hR : Measurable (fun e : C(ℝ, ℝ) =>
      (e.comp ⟨fun t => -(t : ℝ), continuous_subtype_val.neg⟩ : Window b)) :=
    ContinuousMap.measurable_iff_eval.mpr (fun t => ContinuousMap.measurable_eval (-(t : ℝ)))
  exact hL.prodMk (hR.prodMk (measurable_clgRawExteriorMinimum a b))

private theorem clgRawPlaneTriplet_original (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (X : PlaneSnakeTransientLifetime) :
    clgRawPlaneTriplet a b X.val.val = clgPlaneLifetimeReadout (a : ℝ) (b : ℝ) X := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact (clgRawExteriorMinimum_eq a b _ X.val.property.1).trans
        (clgPlaneLifetimeReadout_minimum _ _ (by exact_mod_cast ha) (by exact_mod_cast hb) X).symm

private theorem clgRawPlaneTriplet_wiener (a b : ℝ≥0) (B : Ω × Ω) :
    clgRawPlaneTriplet a b (planeRadialWiener B) =
      (clgRadialWienerWindow a B.1, clgRadialWienerWindow b B.2,
        sInf ((planeRadialWiener B : ℝ → ℝ) '' clgExteriorTimes a b)) := by
  apply Prod.ext
  · ext t
    change planeRadialWiener B t.val = clgRadialWienerWindow a B.1 t
    rw [clgRadialWienerWindow_apply]
    exact planeRadialWiener_right B t.property.1
  · apply Prod.ext
    · ext t
      change planeRadialWiener B (-t.val) = clgRadialWienerWindow b B.2 t
      rw [clgRadialWienerWindow_apply]
      simpa only [neg_neg] using
        (planeRadialWiener_left B (t := -t.val) (neg_nonpos.mpr t.property.1))
    · exact clgRawExteriorMinimum_eq a b _ (planeRadialWiener_nonneg B)

/-- The exterior minimum conditional density on the two complete original
physical plane windows, under the actual transient lifetime law. -/
theorem clgPlaneLifetimeReadout_exteriorMinimum_lintegral
    (hEscape : ClassicalRadialWienerEscapes) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (φ : CLGLifetimeTriplet (a : ℝ) (b : ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ X, φ (clgPlaneLifetimeReadout (a : ℝ) (b : ℝ) X)
      ∂(originalPlaneTransientLifetimeLaw hEscape).toMeasure) =
      ∫⁻ L, ∫⁻ R, ∫⁻ z, φ (L,R,z) ∂volume.withDensity
        (clgPlaneExteriorMinimumDensity (clgWindowFinalHeight a L) (clgWindowFinalHeight b R))
        ∂P.map (clgRadialWienerWindow b) ∂P.map (clgRadialWienerWindow a) := by
  let ν := (originalPlaneTransientLifetimeLaw hEscape).toMeasure
  let E (X : PlaneSnakeTransientLifetime) := X.val.val
  let U := clgRawPlaneTriplet a b
  have hE : Measurable E := measurable_subtype_coe.comp measurable_subtype_coe
  have hU : Measurable U := measurable_clgRawPlaneTriplet a b
  have hMap : ν.map E = planeRadialWienerLaw.toMeasure := originalPlaneTransientLifetimeLaw_map hEscape
  let Ψ (p : (RadialWienerHistory a × RadialWienerHistory b) × ℝ) :=
    φ (clgPlaneHistoryWindow a p.1.1, clgPlaneHistoryWindow b p.1.2, p.2)
  have hΨ : Measurable Ψ := hφ.comp
    (((measurable_clgPlaneHistoryWindow a).comp measurable_fst.fst).prodMk
      (((measurable_clgPlaneHistoryWindow b).comp measurable_fst.snd).prodMk measurable_snd))
  have hTail := clgPlaneRadialWiener_tailMinimum_lintegral a b ha hb Ψ hΨ
  change (∫⁻ B, φ (clgRadialWienerWindow a B.1, clgRadialWienerWindow b B.2,
      sInf ((planeRadialWiener B : ℝ → ℝ) '' clgExteriorTimes a b)) ∂P.prod P) =
    ∫⁻ X, ∫⁻ Y, ∫⁻ z, φ (clgPlaneHistoryWindow a X, clgPlaneHistoryWindow b Y, z)
      ∂volume.withDensity (clgPlaneExteriorMinimumDensity
        ‖radialWienerPastEndpoint 0 a X‖ ‖radialWienerPastEndpoint 0 b Y‖)
        ∂P.map (clgPlaneHistory b) ∂P.map (clgPlaneHistory a) at hTail
  simp_rw [← clgPlaneHistoryWindow_finalHeight] at hTail
  let F (p : Window a × Window b) :=
    ∫⁻ z, φ (p.1,p.2,z) ∂volume.withDensity
      (clgPlaneExteriorMinimumDensity (clgWindowFinalHeight a p.1) (clgWindowFinalHeight b p.2))
  let h (p : (Window a × Window b) × ℝ) :=
    clgPlaneExteriorMinimumDensity (clgWindowFinalHeight a p.1.1) (clgWindowFinalHeight b p.1.2) p.2
  have hh : Measurable h := measurable_clgPlaneExteriorMinimumDensity
    ((measurable_clgWindowFinalHeight a).comp measurable_fst.fst)
    ((measurable_clgWindowFinalHeight b).comp measurable_fst.snd) measurable_snd
  have hPhi : Measurable (fun p : (Window a × Window b) × ℝ => φ (p.1.1,p.1.2,p.2)) :=
    hφ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hF : Measurable F := by
    have hEq (p : Window a × Window b) : F p = ∫⁻ z, h (p,z) * φ (p.1,p.2,z) := by
      exact lintegral_withDensity_eq_lintegral_mul _
        (hh.comp (measurable_const.prodMk measurable_id))
        (hPhi.comp (measurable_const.prodMk measurable_id))
    rw [show F = (fun p => ∫⁻ z, h (p,z) * φ (p.1,p.2,z)) from funext hEq]
    exact (hh.mul hPhi).lintegral_prod_right'
  let W (p : RadialWienerHistory a × RadialWienerHistory b) :=
    (clgPlaneHistoryWindow a p.1, clgPlaneHistoryWindow b p.2)
  have hWa := measurable_clgPlaneHistoryWindow a
  have hWb := measurable_clgPlaneHistoryWindow b
  have hW : Measurable W := hWa.prodMap hWb
  have hMapa : (P.map (clgPlaneHistory a)).map (clgPlaneHistoryWindow a) =
      P.map (clgRadialWienerWindow a) := Measure.map_map hWa (measurable_clgPlaneHistory a)
  have hMapb : (P.map (clgPlaneHistory b)).map (clgPlaneHistoryWindow b) =
      P.map (clgRadialWienerWindow b) := Measure.map_map hWb (measurable_clgPlaneHistory b)
  calc
    _ = ∫⁻ X, φ (U (E X)) ∂ν := by
      apply lintegral_congr
      intro X
      rw [show U (E X) = clgPlaneLifetimeReadout (a : ℝ) (b : ℝ) X from
        clgRawPlaneTriplet_original a b ha hb X]
    _ = ∫⁻ e, φ (U e) ∂ν.map E := (lintegral_map (hφ.comp hU) hE).symm
    _ = ∫⁻ B, φ (U (planeRadialWiener B)) ∂P.prod P := by
      rw [hMap]
      change (∫⁻ e, φ (U e) ∂(P.prod P).map planeRadialWiener) = _
      exact lintegral_map (hφ.comp hU) measurable_planeRadialWiener
    _ = ∫⁻ B, φ (clgRadialWienerWindow a B.1, clgRadialWienerWindow b B.2,
        sInf ((planeRadialWiener B : ℝ → ℝ) '' clgExteriorTimes a b)) ∂P.prod P := by
      apply lintegral_congr
      intro B
      exact congrArg φ (clgRawPlaneTriplet_wiener a b B)
    _ = ∫⁻ X, ∫⁻ Y, F (W (X,Y)) ∂P.map (clgPlaneHistory b) ∂P.map (clgPlaneHistory a) := hTail
    _ = ∫⁻ p, F (W p) ∂(P.map (clgPlaneHistory a)).prod (P.map (clgPlaneHistory b)) :=
      (lintegral_prod _ (hF.comp hW).aemeasurable).symm
    _ = ∫⁻ p, F p ∂((P.map (clgPlaneHistory a)).prod (P.map (clgPlaneHistory b))).map W :=
      (lintegral_map hF hW).symm
    _ = ∫⁻ p, F p ∂(P.map (clgRadialWienerWindow a)).prod (P.map (clgRadialWienerWindow b)) := by
      change (∫⁻ p, F p ∂((P.map (clgPlaneHistory a)).prod (P.map (clgPlaneHistory b))).map
        (Prod.map (clgPlaneHistoryWindow a) (clgPlaneHistoryWindow b))) = _
      rw [← Measure.map_prod_map _ _ hWa hWb, hMapa, hMapb]
    _ = _ := lintegral_prod _ hF.aemeasurable

/-- The original two plane windows and their exterior minimum have the
printed joint density with respect to the two independent BES window
laws and Lebesgue measure on the minimum. -/
theorem clgPlaneLifetimeReadout_exteriorMinimum_law
    (hEscape : ClassicalRadialWienerEscapes) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    (originalPlaneTransientLifetimeLaw hEscape).toMeasure.map
        (clgPlaneLifetimeReadout (a : ℝ) (b : ℝ)) =
      ((P.map (clgRadialWienerWindow a)).prod
        ((P.map (clgRadialWienerWindow b)).prod (volume : Measure ℝ))).withDensity
        (fun p : CLGLifetimeTriplet (a : ℝ) (b : ℝ) =>
          clgPlaneExteriorMinimumDensity (clgWindowFinalHeight a p.1)
            (clgWindowFinalHeight b p.2.1) p.2.2) := by
  let ν := (originalPlaneTransientLifetimeLaw hEscape).toMeasure
  let A := P.map (clgRadialWienerWindow a)
  let B := P.map (clgRadialWienerWindow b)
  let K := CLGLifetimeTriplet (a : ℝ) (b : ℝ)
  let h (p : K) := clgPlaneExteriorMinimumDensity (clgWindowFinalHeight a p.1)
    (clgWindowFinalHeight b p.2.1) p.2.2
  have hh : Measurable h := measurable_clgPlaneExteriorMinimumDensity
    ((measurable_clgWindowFinalHeight a).comp measurable_fst)
    ((measurable_clgWindowFinalHeight b).comp measurable_snd.fst) measurable_snd.snd
  change ν.map (clgPlaneLifetimeReadout (a : ℝ) (b : ℝ)) =
    (A.prod (B.prod (volume : Measure ℝ))).withDensity h
  refine Measure.ext fun S hS => ?_
  let φ : K → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ p, φ p ∂ν.map (clgPlaneLifetimeReadout (a : ℝ) (b : ℝ))) =
    ∫⁻ p, φ p ∂(A.prod (B.prod (volume : Measure ℝ))).withDensity h
  rw [lintegral_map hφ (measurable_clgPlaneLifetimeReadout (a : ℝ) (b : ℝ)),
    clgPlaneLifetimeReadout_exteriorMinimum_lintegral hEscape a b ha hb φ hφ,
    lintegral_withDensity_eq_lintegral_mul _ hh hφ, lintegral_prod _ (hh.mul hφ).aemeasurable]
  apply lintegral_congr
  intro L
  have hF : Measurable (fun p : Window b × ℝ => h (L,p) * φ (L,p)) :=
    (hh.mul hφ).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ R, ∫⁻ z, h (L,R,z) * φ (L,R,z) ∂volume ∂B := by
      apply lintegral_congr
      intro R
      exact lintegral_withDensity_eq_lintegral_mul _
        (hh.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (hφ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    _ = _ := (lintegral_prod _ hF.aemeasurable).symm

end WP.V5.Brownian.TangentCoding
