import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWiener

/-! Support and compact-interval regularity of the concrete two-sided
BES(3) lifetime. The only external input here is ordinary transience
of three independent standard Wiener coordinates. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory WithLp
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev PlaneRadialCoordinates := RadialWienerCoordinates × RadialWienerCoordinates

private def planeRadialCoordinatesMeasure : Measure PlaneRadialCoordinates :=
  radialWienerCoordinatesLaw.prod radialWienerCoordinatesLaw

private theorem planeRadialCoordinates_measurePreserving_fst :
    MeasurePreserving Prod.fst planeRadialCoordinatesMeasure radialWienerCoordinatesLaw :=
  measurePreserving_fst

private theorem planeRadialCoordinates_measurePreserving_snd :
    MeasurePreserving Prod.snd planeRadialCoordinatesMeasure radialWienerCoordinatesLaw :=
  measurePreserving_snd

theorem measurableSet_holderPlaneInterval (n : ℕ) :
    MeasurableSet {X : C(ℝ, ℝ) | ∃ K : ℝ≥0,
      HolderOnWith K (1 / 8) X (Icc (-((n : ℝ) + 1)) (n + 1))} := by
  let J := Icc (-((n : ℝ) + 1)) (n + 1)
  have hClosed (k : ℕ) :
      IsClosed {X : C(ℝ, ℝ) | HolderOnWith (k : ℝ≥0) (1 / 8) X J} := by
    have hEq : {X : C(ℝ, ℝ) | HolderOnWith (k : ℝ≥0) (1 / 8) X J} =
        ⋂ s : J, ⋂ t : J, {X : C(ℝ, ℝ) |
          edist (X s) (X t) ≤ (k : ℝ≥0∞) * edist (s:ℝ) t ^ (1/8:ℝ)} := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · exact fun h s t => h.edist_le s.property t.property
      · intro h s hs t ht
        exact h ⟨s,hs⟩ ⟨t,ht⟩
    rw [hEq]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le ((show Continuous (fun X : C(ℝ, ℝ) => X s) by fun_prop).edist
        (show Continuous (fun X : C(ℝ, ℝ) => X t) by fun_prop)) continuous_const
  have hSet : {X : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K (1 / 8) X J} =
      ⋃ k : ℕ, {X : C(ℝ, ℝ) | HolderOnWith (k : ℝ≥0) (1 / 8) X J} := by
    ext X
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨k,hk⟩ := exists_nat_ge K
      exact ⟨k,hK.mono_const hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,hk⟩
  rw [hSet]
  exact MeasurableSet.iUnion fun k => (hClosed k).measurableSet

private theorem planeRadialWiener_holder
    (b : PlaneRadialCoordinates) (n : ℕ)
    (hPlus : ∃ C : ℝ≥0, HolderOnWith C (1 / 8) (radialWiener b.1) (Icc 0 (n + 1)))
    (hMinus : ∃ C : ℝ≥0, HolderOnWith C (1 / 8) (radialWiener b.2) (Icc 0 (n + 1))) :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 8) (planeRadialWiener b)
      (Icc (-((n : ℝ) + 1)) (n + 1)) := by
  obtain ⟨C,hC⟩ := hPlus
  obtain ⟨D,hD⟩ := hMinus
  let J := Icc (-((n : ℝ) + 1)) (n + 1)
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hCast : ((n : ℝ) + 1).toNNReal = (n + 1 : ℝ≥0) := by
    apply NNReal.eq
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      Real.coe_toNNReal ((n : ℝ)+1) hn
  have hMapsPlus : MapsTo Real.toNNReal J (Icc 0 (n + 1 : ℝ≥0)) :=
    fun _ ht => ⟨zero_le, hCast ▸ Real.toNNReal_mono ht.2⟩
  have hMapsMinus : MapsTo (fun t : ℝ => (-t).toNNReal) J (Icc 0 (n + 1 : ℝ≥0)) :=
    fun t ht => ⟨zero_le, hCast ▸ Real.toNNReal_mono (show -t ≤ (n:ℝ)+1 by linarith [ht.1])⟩
  have hNeg : LipschitzWith 1 (fun t : ℝ => -t) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  have LPlus := Real.lipschitzWith_toNNReal
  have LMinus : LipschitzWith 1 (fun t : ℝ => (-t).toNNReal) := by
    simpa only [mul_one,Function.comp_def] using LPlus.comp hNeg
  have hp := hC.comp ((holderWith_one.mpr LPlus).holderOnWith J) hMapsPlus
  have hm := hD.comp ((holderWith_one.mpr LMinus).holderOnWith J) hMapsMinus
  simp only [NNReal.one_rpow, mul_one] at hp hm
  refine ⟨C+D,?_⟩
  intro x hx y hy
  change edist (radialWiener b.1 x.toNNReal + radialWiener b.2 (-x).toNNReal)
    (radialWiener b.1 y.toNNReal + radialWiener b.2 (-y).toNNReal) ≤ _
  rw [ENNReal.coe_add,add_mul]
  exact (edist_add_add_le ..).trans (add_le_add (hp.edist_le hx hy) (hm.edist_le hx hy))

/-- The two-sided original lifetime has exactly the regularity
required by the continuous conditional plane snake kernel. -/
theorem ae_holder_planeRadialWienerLaw :
    ∀ᵐ (X : C(ℝ, ℝ)) ∂planeRadialWienerLaw.toMeasure, ∀ n : ℕ, ∃ K : ℝ≥0,
      HolderOnWith K (1 / 8) X (Icc (-((n : ℝ) + 1)) (n + 1)) := by
  apply ae_all_iff.mpr
  intro n
  refine (ae_map_iff measurable_planeRadialWiener.aemeasurable
    (measurableSet_holderPlaneInterval n)).mpr ?_
  have hPlus := planeRadialCoordinates_measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_holder_radialWiener (n+1))
  have hMinus := planeRadialCoordinates_measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_holder_radialWiener (n+1))
  filter_upwards [hPlus,hMinus] with b hbPlus hbMinus
  exact planeRadialWiener_holder b n hbPlus hbMinus

/-- Transience of standard three-dimensional Brownian motion on this
specific independent Wiener product (Mörters–Peres, Theorem 3.20). -/
def ClassicalRadialWienerEscapes : Prop :=
  ∀ᵐ B ∂radialWienerCoordinatesLaw, Tendsto
    (fun t : ℝ≥0 => ‖(toLp 2 (fun i : Fin 3 => B i t) : EuclideanSpace ℝ (Fin 3))‖)
    atTop atTop

theorem measurableSet_realPath_diverges_atTop :
    MeasurableSet {X : C(ℝ, ℝ) | Tendsto X atTop atTop} := by
  have hEq : {X : C(ℝ, ℝ) | Tendsto X atTop atTop} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ t : Ici (m:ℝ), {X : C(ℝ, ℝ) | (n:ℝ) ≤ X t} := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      obtain ⟨r,hr⟩ := eventually_atTop.mp (tendsto_atTop.mp h (n:ℝ))
      obtain ⟨m,hm⟩ := exists_nat_ge r
      exact ⟨m,fun t => hr t (hm.trans t.property)⟩
    · intro h
      apply tendsto_atTop.mpr
      intro r
      obtain ⟨n,hn⟩ := exists_nat_ge r
      obtain ⟨m,hm⟩ := h n
      exact eventually_atTop.mpr ⟨(m:ℝ),fun _ ht => hn.trans (hm ⟨_,ht⟩)⟩
  rw [hEq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  have hClosed (t : Ici (m:ℝ)) : IsClosed {X : C(ℝ, ℝ) | (n:ℝ) ≤ X t} :=
    isClosed_le continuous_const (by fun_prop)
  exact (isClosed_iInter hClosed).measurableSet

theorem measurableSet_realPath_diverges_atBot :
    MeasurableSet {X : C(ℝ, ℝ) | Tendsto X atBot atTop} := by
  let reflect (X : C(ℝ, ℝ)) := X.comp ⟨fun t : ℝ => -t, continuous_neg⟩
  have hMeas : Measurable reflect := ContinuousMap.measurable_iff_eval.mpr
    fun t => ContinuousMap.measurable_eval (-t)
  have hEq : {X : C(ℝ, ℝ) | Tendsto X atBot atTop} =
      reflect ⁻¹' {X : C(ℝ, ℝ) | Tendsto X atTop atTop} := by
    ext X
    change Tendsto X atBot atTop ↔ Tendsto (fun t : ℝ => X (-t)) atTop atTop
    constructor
    · exact fun h => h.comp tendsto_neg_atTop_atBot
    · intro h
      simpa only [Function.comp_def,neg_neg] using h.comp (tendsto_neg_atBot_atTop (G := ℝ))
  rw [hEq]
  exact hMeas measurableSet_realPath_diverges_atTop

/-- Both tails of the original plane lifetime escape to infinity, from
ordinary three-dimensional transience and the actual independent
two-sided construction. -/
theorem ae_planeRadialWienerLaw_diverges
    (hEscape : ClassicalRadialWienerEscapes) :
    ∀ᵐ (X : C(ℝ, ℝ)) ∂planeRadialWienerLaw.toMeasure, Tendsto X atBot atTop ∧ Tendsto X atTop atTop := by
  have hRadial : ∀ᵐ B ∂radialWienerCoordinatesLaw, Tendsto (radialWiener B) atTop atTop := by
    filter_upwards [hEscape,ae_radialWiener_eq_norm] with B hB hNorm
    exact hB.congr (fun t => (hNorm t).symm)
  refine (ae_map_iff measurable_planeRadialWiener.aemeasurable
    (measurableSet_realPath_diverges_atBot.inter measurableSet_realPath_diverges_atTop)).mpr ?_
  have hPlus := planeRadialCoordinates_measurePreserving_fst.quasiMeasurePreserving.ae hRadial
  have hMinus := planeRadialCoordinates_measurePreserving_snd.quasiMeasurePreserving.ae hRadial
  filter_upwards [hPlus,hMinus] with b hbPlus hbMinus
  constructor
  · have h := hbMinus.comp (tendsto_real_toNNReal_atTop.comp
      (tendsto_neg_atBot_atTop (G := ℝ)))
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    exact (planeRadialWiener_left b ht).symm
  · have h := hbPlus.comp tendsto_real_toNNReal_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (planeRadialWiener_right b ht).symm

end WP.V5.Brownian.TangentCoding
