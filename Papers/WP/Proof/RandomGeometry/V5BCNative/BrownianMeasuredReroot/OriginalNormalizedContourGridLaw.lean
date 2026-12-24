import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialFiniteGridReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourGrid
import Papers.WP.Proof.Probability.OriginalWienerPinnedRadialScaling

/-! The original normalized contour and the compact pinned Wiener bridge
have the same joint height and interval-minimum law on every finite grid. -/

noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- Physical times of all the observed interior anchors. -/
def radialGridAnchorTime (a : ℝ≥0) : (n : ℕ) → (Fin n → ℝ≥0) → Fin (n + 1) → ℝ≥0
  | 0, _ => fun _ => a
  | n + 1, Δ =>
    Fin.snoc (radialGridAnchorTime a n (fun i => Δ i.castSucc)) (radialGridEnd a (n + 1) Δ)

theorem radialGridAnchorTime_zero (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    radialGridAnchorTime a n Δ 0 = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [radialGridAnchorTime, ← Fin.castSucc_zero, Fin.snoc_castSucc, ih]

theorem radialGridAnchorTime_last (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    radialGridAnchorTime a n Δ (Fin.last n) = radialGridEnd a n Δ := by
  cases n with
  | zero => rfl
  | succ n => rw [radialGridAnchorTime, Fin.snoc_last]

theorem radialGridAnchorTime_succ (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) (i : Fin n) :
    radialGridAnchorTime a n Δ i.succ = radialGridAnchorTime a n Δ i.castSucc + Δ i := by
  induction n with
  | zero => exact isEmptyElim i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, radialGridAnchorTime_last, radialGridAnchorTime,
        Fin.snoc_castSucc, radialGridAnchorTime_last, radialGridEnd]
    · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [hCast, radialGridAnchorTime, Fin.snoc_castSucc, Fin.snoc_castSucc, ih]

theorem radialGridAnchorTime_congr (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0)
    (b : Fin (n + 1) → ℝ≥0) (hb₀ : b 0 = a)
    (hb : ∀ i : Fin n, b i.succ = b i.castSucc + Δ i) :
    radialGridAnchorTime a n Δ = b := by
  funext i
  induction i using Fin.induction with
  | zero => rw [radialGridAnchorTime_zero, hb₀]
  | succ i ih => rw [radialGridAnchorTime_succ, hb, ih]

private theorem restrictRadialPrefix_compactRadialLifetime (s t : ℝ≥0) (e : C(ℝ, ℝ)) :
    restrictRadialPrefix s t (compactRadialLifetime (s + t) e) = compactRadialLifetime s e := by
  ext j
  rfl

private theorem compactRadialGap_compactRadialLifetime_minimum (s t : ℝ≥0) (e : C(ℝ, ℝ)) :
    compactWienerMinimum t (compactRadialGap s t (compactRadialLifetime (s + t) e)) =
      finiteLifetimeCovariance e (s : ℝ) (↑(s + t) : ℝ) := by
  have hst : (s : ℝ) ≤ (↑(s + t) : ℝ) := by
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right t.property
  change sInf (range (fun j : Iic t => e (↑(s + j.val) : ℝ))) =
    sInf (e '' uIcc (s : ℝ) (↑(s + t) : ℝ))
  rw [uIcc_of_le hst]
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(↑(s + j.val) : ℝ), ⟨?_, ?_⟩, rfl⟩
    · rw [NNReal.coe_add]
      exact le_add_of_nonneg_right j.val.property
    · exact_mod_cast (add_le_add (show s ≤ s from le_rfl) j.property)
  · rintro ⟨v, hv, rfl⟩
    have hLow := sub_nonneg.mpr hv.1
    have hHigh : (v - (s : ℝ)).toNNReal ≤ t := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [NNReal.coe_add] at hv
      linarith only [hv.2]
    refine ⟨⟨(v - (s : ℝ)).toNNReal, mem_Iic.mpr hHigh⟩, ?_⟩
    change e (↑(s + (v - (s : ℝ)).toNNReal) : ℝ) = e v
    rw [NNReal.coe_add, Real.coe_toNNReal _ hLow]
    congr 1
    ring

/-- Reading the physical grid as a compact path or directly as the same
continuous lifetime gives the same values and true interval infima. -/
theorem readCompactRadialGrid_compactRadialLifetime (a : ℝ≥0) (n : ℕ)
    (Δ : Fin n → ℝ≥0) (e : C(ℝ, ℝ)) :
    readCompactRadialGrid a n Δ (compactRadialLifetime (radialGridEnd a n Δ) e) =
      (e (a : ℝ), fun i => e (radialGridAnchorTime a n Δ i.succ : ℝ),
        fun i => finiteLifetimeCovariance e (radialGridAnchorTime a n Δ i.castSucc : ℝ)
          (radialGridAnchorTime a n Δ i.succ : ℝ)) := by
  induction n with
  | zero =>
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      exact isEmptyElim i
    · funext i
      exact isEmptyElim i
  | succ n ih =>
    let Δ₀ : Fin n → ℝ≥0 := fun i => Δ i.castSucc
    let s := radialGridEnd a n Δ₀
    let t := Δ (Fin.last n)
    let g := compactRadialLifetime (s + t) e
    change appendRadialGridGap n
      (readCompactRadialGrid a n Δ₀ (restrictRadialPrefix s t g), e (↑(s + t) : ℝ),
        compactWienerMinimum t (compactRadialGap s t g)) = _
    rw [show restrictRadialPrefix s t g = compactRadialLifetime s e from
      restrictRadialPrefix_compactRadialLifetime s t e, ih,
      show compactWienerMinimum t (compactRadialGap s t g) =
        finiteLifetimeCovariance e (s : ℝ) (↑(s + t) : ℝ) from
        compactRadialGap_compactRadialLifetime_minimum s t e]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [appendRadialGridGap, Fin.snoc_last, Fin.succ_last, radialGridAnchorTime_last]
        rfl
      · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        simp only [appendRadialGridGap, Fin.snoc_castSucc, hCast, radialGridAnchorTime, Δ₀]
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [appendRadialGridGap, Fin.snoc_last, Fin.succ_last, radialGridAnchorTime_last]
        have hTime : radialGridAnchorTime a (n + 1) Δ (Fin.last n).castSucc = s := by
          rw [radialGridAnchorTime, Fin.snoc_castSucc, radialGridAnchorTime_last]
        rw [hTime]
        rfl
      · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        simp only [appendRadialGridGap, Fin.snoc_castSucc, hCast, radialGridAnchorTime, Δ₀]

private theorem scaledRadialLifetime_one_map :
    (scaledExcursionRadialBridgeLaw 1).toMeasure =
      normalizedExcursionRadialBridgeLaw.toMeasure := by
  have hId : scaledRadialLifetime 1 = id := by
    funext e
    ext x
    change (1 : ℝ) ^ 2 * e (x / (1 : ℝ) ^ 4) = e x
    simp
  change normalizedExcursionRadialBridgeLaw.toMeasure.map (scaledRadialLifetime 1) = _
  rw [hId, Measure.map_id]

/-- Lift the complete joint law of the actual pinned bridge to the
original normalized lifetime with the same ordered physical times. -/
theorem normalizedExcursionRadialBridgeLaw_finiteGrid_law (n : ℕ)
    (a : ℝ≥0) (Δ : Fin (n + 1) → ℝ≥0) (u : ℝ≥0)
    (hDuration : radialGridEnd a (n + 1) Δ + u = 1)
    (b : Fin (n + 2) → I)
    (hb : ∀ i, (b i : ℝ) = radialGridAnchorTime a (n + 1) Δ i) :
    radialWienerCoordinatesLaw.map (readPinnedRadialGrid a (n + 1) Δ u) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (readNormalizedContourGrid n b) := by
  let s := radialGridEnd a (n + 1) Δ
  let f := readCompactRadialGrid a (n + 1) Δ ∘ restrictRadialPrefix s u
  have hf : Measurable f := (measurable_readCompactRadialGrid a (n + 1) Δ).comp
    (continuous_restrictRadialPrefix s u).measurable
  have hPinned := original_pinnedRadius_scaledExcursion_law 1 (by norm_num)
  have hTime : ((1 : ℝ) ^ 4).toNNReal = s + u := by
    change _ = radialGridEnd a (n + 1) Δ + u
    rw [hDuration]
    norm_num
  change radialWienerCoordinatesLaw.map (wienerCompactPinnedRadius ((1 : ℝ) ^ 4).toNNReal) =
    (scaledExcursionRadialBridgeLaw 1).toMeasure.map
      (compactRadialLifetime ((1 : ℝ) ^ 4).toNNReal) at hPinned
  rw [hTime, scaledRadialLifetime_one_map] at hPinned
  have hLaw := congrArg (Measure.map f) hPinned
  rw [Measure.map_map hf (measurable_wienerCompactPinnedRadius (s + u)),
    Measure.map_map hf (measurable_compactRadialLifetime (s + u))] at hLaw
  have hRead : f ∘ compactRadialLifetime (s + u) = readNormalizedContourGrid n b := by
    funext e
    change readCompactRadialGrid a (n + 1) Δ
      (restrictRadialPrefix s u (compactRadialLifetime (s + u) e)) = _
    rw [restrictRadialPrefix_compactRadialLifetime, readCompactRadialGrid_compactRadialLifetime]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change e (a : ℝ) = e (b 0 : ℝ)
      rw [hb, radialGridAnchorTime_zero]
    · funext i
      change e (radialGridAnchorTime a (n + 1) Δ i.succ : ℝ) = e (b i.succ : ℝ)
      rw [hb]
    · funext i
      change _ = finiteLifetimeCovariance e (b i.castSucc : ℝ) (b i.succ : ℝ)
      rw [hb, hb]
  rw [hRead] at hLaw
  exact hLaw

end WP.V5.Brownian.MeasuredReroot
