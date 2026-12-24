import Papers.WP.Proof.Probability.OriginalRadialWienerPathLaw
import Papers.WP.Proof.Probability.OriginalWienerVectorBridge
import Mathlib.Probability.ConditionalProbability

/-! The actual compact BES(3) radius conditioned on its terminal height
uses the positive one-dimensional Wiener bridge between those heights. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ω := RadialWienerCoordinates
private abbrev W := standardWienerPathLaw.toMeasure
private abbrev P := radialWienerCoordinatesLaw
private abbrev Path (T : ℝ≥0) := C(Iic T,ℝ)

/-- Attach the observed physical endpoints to the original centered
scalar Wiener bridge. -/
def attachScalarBridgeEndpoints (T : ℝ≥0) (x : ℝ) (p : ℝ × Path T) : Path T :=
  ⟨fun t => x+((t.val:ℝ)/(T:ℝ))*(p.1-x)+p.2 t, by fun_prop⟩

theorem measurable_attachScalarBridgeEndpoints (T : ℝ≥0) (x : ℝ) :
    Measurable (attachScalarBridgeEndpoints T x) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : ℝ × Path T => x+((t.val:ℝ)/(T:ℝ))*(p.1-x)+p.2 t)
  exact (measurable_const.add (measurable_const.mul (measurable_fst.sub_const x))).add
    ((ContinuousMap.measurable_eval t).comp measurable_snd)

private theorem attachScalarBridgeEndpoints_original (T : ℝ≥0) (x : ℝ) (B : C(ℝ≥0,ℝ)) :
    attachScalarBridgeEndpoints T x (x+B T,wienerCompactBridge T B) =
      wienerPast T (shiftedWiener x B) := by
  ext t
  change x+((t.val:ℝ)/(T:ℝ))*(x+B T-x)+
    (B t.val-((t.val:ℝ)/(T:ℝ))*B T) = x+B t.val
  ring

private theorem measurableSet_bridgePositive (T : ℝ≥0) (x : ℝ) :
    MeasurableSet {p : ℝ × Path T | p.2 ∈ bridgeAboveZero T x p.1} := by
  rw [show {p : ℝ × Path T | p.2 ∈ bridgeAboveZero T x p.1} =
      ⋂ t : Iic T, {p : ℝ × Path T | 0 ≤ x+((t.val:ℝ)/(T:ℝ))*(p.1-x)+p.2 t} by
    ext p; simp [bridgeAboveZero]]
  exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet

private theorem aboveZero_of_original (T : ℝ≥0) (x : ℝ) (B : C(ℝ≥0,ℝ)) :
    wienerCompactBridge T B ∈ bridgeAboveZero T x (x+B T) ↔ B ∈ wienerAboveBarrier T x := by
  have h (t : Iic T) :
      x+((t.val:ℝ)/(T:ℝ))*(x+B T-x)+(wienerCompactBridge T B) t = x+B t.val :=
    congrArg (fun p : Path T => p t) (attachScalarBridgeEndpoints_original T x B)
  change (∀ t : Iic T, 0 ≤ x+((t.val:ℝ)/(T:ℝ))*(x+B T-x)+(wienerCompactBridge T B) t) ↔
    ∀ t : ℝ≥0, t ≤ T → 0 ≤ x+B t
  simp only [h]
  exact ⟨fun h t ht => h ⟨t,ht⟩, fun h t => h t.val t.property⟩

/-- The joint path and endpoint law of the shifted original radius, with
the explicit survival event of the actual one-dimensional bridge. -/
theorem shiftedRadialWiener_endpoint_bridge_lintegral (v : R3) (hv : v ≠ 0)
    (T : ℝ≥0) (hT : 0 < T) (φ : ℝ × Path T → ℝ≥0∞) (hφ : Measurable φ) :
    let x := ‖v‖
    let C := W.map (wienerCompactBridge T)
    (∫⁻ B, φ (shiftedRadialWiener v B T, wienerPast T (shiftedRadialWiener v B)) ∂P) =
      ∫⁻ y, ENNReal.ofReal (y/x) *
        (∫⁻ g in bridgeAboveZero T x y, φ (y,attachScalarBridgeEndpoints T x (y,g)) ∂C)
        ∂gaussianReal x T := by
  intro x C
  let _ : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff
    (measurable_wienerCompactBridge T).aemeasurable).2 inferInstance
  let t : Iic T := ⟨T,mem_Iic.mpr le_rfl⟩
  let read (p : Path T) := φ (p t,p)
  let R (B : Ω) := wienerPast T (shiftedRadialWiener v B)
  let A (B : C(ℝ≥0,ℝ)) := wienerPast T (shiftedWiener x B)
  let J (B : C(ℝ≥0,ℝ)) := (x+B T,wienerCompactBridge T B)
  let w (y : ℝ) := ENNReal.ofReal (y/x)
  let E : Set (ℝ × Path T) := {p | p.2 ∈ bridgeAboveZero T x p.1}
  let f (p : ℝ × Path T) := φ (p.1,attachScalarBridgeEndpoints T x p)
  let F (p : ℝ × Path T) := E.indicator (fun p => w p.1 * f p) p
  have hR : Measurable R :=
    (measurable_wienerPast T).comp (measurable_shiftedRadialWiener v)
  have hA : Measurable A :=
    (measurable_wienerPast T).comp (measurable_shiftedWiener x)
  have hJ : Measurable J :=
    (measurable_const.add (ContinuousMap.measurable_eval T)).prodMk (measurable_wienerCompactBridge T)
  have hRead : Measurable read := hφ.comp ((ContinuousMap.measurable_eval t).prodMk measurable_id)
  have hw : Measurable w := (measurable_id.div_const x).ennreal_ofReal
  have hW : Measurable (fun B : C(ℝ≥0,ℝ) => w (x+B T)) :=
    hw.comp (measurable_const.add (ContinuousMap.measurable_eval T))
  have hE : MeasurableSet E := measurableSet_bridgePositive T x
  have hf : Measurable f := hφ.comp (measurable_fst.prodMk (measurable_attachScalarBridgeEndpoints T x))
  have hF : Measurable F := ((hw.comp measurable_fst).mul hf).indicator hE
  have hLaw : P.map R = ((W.restrict (wienerAboveBarrier T x)).withDensity
      (fun B => w (x+B T))).map A :=
    shifted_radialWiener_compactPathLaw v hv T
  calc
    _ = ∫⁻ B, read (R B) ∂P := rfl
    _ = ∫⁻ p, read p ∂P.map R := (lintegral_map hRead hR).symm
    _ = ∫⁻ B in wienerAboveBarrier T x, w (x+B T)*read (A B) ∂W := by
      rw [hLaw, lintegral_map hRead hA]
      have hr : Measurable (fun B => read (A B)) := hRead.comp hA
      exact lintegral_withDensity_eq_lintegral_mul _ hW hr
    _ = ∫⁻ B, F (J B) ∂W := by
      rw [← lintegral_indicator (measurableSet_wienerAboveBarrier T x)]
      apply lintegral_congr
      intro B
      have hJmember : J B ∈ E ↔ B ∈ wienerAboveBarrier T x := aboveZero_of_original T x B
      by_cases hB : B ∈ wienerAboveBarrier T x
      · rw [indicator_of_mem hB]
        unfold F
        rw [indicator_of_mem (hJmember.mpr hB)]
        change w (x+B T)*φ (x+B T,A B) =
          w (x+B T)*φ (x+B T,attachScalarBridgeEndpoints T x (J B))
        rw [attachScalarBridgeEndpoints_original]
      · rw [indicator_of_notMem hB]
        exact (indicator_of_notMem (hJmember.not.mpr hB) (fun p => w p.1*f p)).symm
    _ = ∫⁻ q, F q ∂(gaussianReal x T).prod C := by
      rw [← lintegral_map hF hJ]
      exact congrArg (fun ν : Measure (ℝ × Path T) => ∫⁻ q, F q ∂ν)
        (wienerTerminal_compactBridge_law T hT x)
    _ = _ := by
      rw [lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr
      intro y
      have hSlice : MeasurableSet (bridgeAboveZero T x y) :=
        (measurable_const.prodMk measurable_id) hE
      have hfSlice : Measurable (fun g => f (y,g)) := hf.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ q, (bridgeAboveZero T x y).indicator (fun g => w y * f (y,g)) q ∂C) =
        w y * ∫⁻ g in bridgeAboveZero T x y, f (y,g) ∂C
      rw [lintegral_indicator hSlice, lintegral_const_mul _ hfSlice]

/-- For the literal shifted BES(3) path, disintegration at the positive
terminal height gives the exact positive scalar bridge. Its endpoint
marginal is the original radial killed transition. -/
theorem shiftedRadialWiener_endpoint_positiveBridge_lintegral (v : R3) (hv : v ≠ 0)
    (T : ℝ≥0) (hT : 0 < T) (φ : ℝ × Path T → ℝ≥0∞) (hφ : Measurable φ) :
    let x := ‖v‖
    let C := W.map (wienerCompactBridge T)
    (∫⁻ B, φ (shiftedRadialWiener v B T, wienerPast T (shiftedRadialWiener v B)) ∂P) =
      ∫⁻ y, (∫⁻ g, φ (y,attachScalarBridgeEndpoints T x (y,g)) ∂ProbabilityTheory.cond C (bridgeAboveZero T x y))
        ∂(killedWienerEndpoint T x).withDensity (fun y => ENNReal.ofReal (y/x)) := by
  intro x C
  let _ : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff
    (measurable_wienerCompactBridge T).aemeasurable).2 inferInstance
  let E : Set (ℝ × Path T) := {p | p.2 ∈ bridgeAboveZero T x p.1}
  let q (y : ℝ) := C (bridgeAboveZero T x y)
  let w (y : ℝ) := ENNReal.ofReal (y/x)
  let f (p : ℝ × Path T) := φ (p.1,attachScalarBridgeEndpoints T x p)
  let g (y : ℝ) := ∫⁻ u in bridgeAboveZero T x y, f (y,u) ∂C
  let H (y : ℝ) := ∫⁻ u, f (y,u) ∂ProbabilityTheory.cond C (bridgeAboveZero T x y)
  have hE : MeasurableSet E := measurableSet_bridgePositive T x
  have hq : Measurable q := measurable_measure_prodMk_left hE
  have hw : Measurable w := (measurable_id.div_const x).ennreal_ofReal
  have hf : Measurable f :=
    hφ.comp (measurable_fst.prodMk (measurable_attachScalarBridgeEndpoints T x))
  have hg : Measurable g := by
    have hRead : Measurable (fun y : ℝ => ∫⁻ u, E.indicator f (y,u) ∂C) :=
      (hf.indicator hE).lintegral_prod_right'
    have he : (fun y : ℝ => ∫⁻ u, E.indicator f (y,u) ∂C) = g := by
      funext y
      have hSlice : MeasurableSet (bridgeAboveZero T x y) :=
        (measurable_const.prodMk measurable_id) hE
      exact lintegral_indicator hSlice _
    rwa [he] at hRead
  have hH (y : ℝ) : H y = (q y)⁻¹ * g y := by
    unfold H ProbabilityTheory.cond
    rw [lintegral_smul_measure,smul_eq_mul]
  have hHm : Measurable H := by
    have he : H = fun y => (q y)⁻¹ * g y := funext hH
    rw [he]
    exact hq.inv.mul hg
  have hK : killedWienerEndpoint T x = (gaussianReal x T).withDensity q :=
    killedWienerEndpoint_eq_bridgeWeight T hT x
  change (∫⁻ B, φ (shiftedRadialWiener v B T, wienerPast T (shiftedRadialWiener v B)) ∂P) =
    ∫⁻ y, H y ∂(killedWienerEndpoint T x).withDensity w
  rw [hK, ← withDensity_mul _ hq hw, lintegral_withDensity_eq_lintegral_mul _ (hq.mul hw) hHm]
  calc
    _ = ∫⁻ y, w y*g y ∂gaussianReal x T := shiftedRadialWiener_endpoint_bridge_lintegral v hv T hT φ hφ
    _ = _ := by
      apply lintegral_congr
      intro y
      by_cases hy : q y = 0
      · have hg0 : g y = 0 := by
          have hZero : C.restrict (bridgeAboveZero T x y) = 0 :=
            Measure.restrict_eq_zero.mpr hy
          unfold g
          rw [hZero, lintegral_zero_measure]
        simp [hy,hg0]
      · have hqFin : q y ≠ ∞ := measure_ne_top C _
        change w y*g y = (q y*w y)*H y
        rw [hH, mul_assoc, mul_left_comm (w y), ← mul_assoc,
          ENNReal.mul_inv_cancel hy hqFin, one_mul]

end WP.Probability.Wiener
