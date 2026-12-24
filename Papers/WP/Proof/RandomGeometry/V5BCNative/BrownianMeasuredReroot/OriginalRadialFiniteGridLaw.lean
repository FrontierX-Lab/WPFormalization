import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialGapIteration
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact iteration of the original radial endpoint/minimum transition
on a finite ordered grid of physical gap durations. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- A first interior height and the additional heights and gap minima. -/
abbrev RadialGridData (n : ℕ) := ℝ × ((Fin n → ℝ) × (Fin n → ℝ))

/-- Read the final time of the ordered grid. -/
def radialGridEnd (a : ℝ≥0) : (n : ℕ) → (Fin n → ℝ≥0) → ℝ≥0
  | 0, _ => a
  | n + 1, Δ => radialGridEnd a n (fun i => Δ i.castSucc) + Δ (Fin.last n)

private theorem radialGridEnd_pos (a : ℝ≥0) (ha : 0 < a) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    0 < radialGridEnd a n Δ := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    exact add_pos_of_pos_of_nonneg (ih (fun i => Δ i.castSucc)) (Δ (Fin.last n)).property

def firstRadialGridData (x : ℝ) : RadialGridData 0 :=
  (x, fun _ => 0, fun _ => 0)

/-- Append the observation at the next physical gap. -/
def appendRadialGridGap (n : ℕ) (p : RadialGridData n × (ℝ × ℝ)) : RadialGridData (n + 1) :=
  (p.1.1, Fin.snoc p.1.2.1 p.2.1, Fin.snoc p.1.2.2 p.2.2)

private theorem measurable_appendRadialGridGap (n : ℕ) : Measurable (appendRadialGridGap n) := by
  refine measurable_fst.fst.prodMk ((measurable_pi_iff.mpr ?_).prodMk (measurable_pi_iff.mpr ?_))
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendRadialGridGap, Fin.snoc_last] using
        (measurable_snd.fst : Measurable (fun p : RadialGridData n × (ℝ × ℝ) => p.2.1))
    · change Measurable (fun p : RadialGridData n × (ℝ × ℝ) =>
        (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.1 p.2.1) j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.snd.fst
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendRadialGridGap, Fin.snoc_last] using
        (measurable_snd.snd : Measurable (fun p : RadialGridData n × (ℝ × ℝ) => p.2.2))
    · change Measurable (fun p : RadialGridData n × (ℝ × ℝ) =>
        (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.2 p.2.2) j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.snd.snd

def lastRadialGridHeight : (n : ℕ) → RadialGridData n → ℝ
  | 0, p => p.1
  | n + 1, p => p.2.1 (Fin.last n)

theorem measurable_lastRadialGridHeight (n : ℕ) :
    Measurable (lastRadialGridHeight n) := by
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply (Fin.last n)).comp measurable_snd.fst

/-- Read the original radial path's actual grid heights and physical
gap minima through its last anchor. -/
def readCompactRadialGrid (a : ℝ≥0) : (n : ℕ) → (Δ : Fin n → ℝ≥0) →
    C(Iic (radialGridEnd a n Δ), ℝ) → RadialGridData n
  | 0, _, g => firstRadialGridData (g ⟨a, mem_Iic.mpr le_rfl⟩)
  | n + 1, Δ, g =>
    let Δ₀ : Fin n → ℝ≥0 := fun i => Δ i.castSucc
    let s := radialGridEnd a n Δ₀
    let t := Δ (Fin.last n)
    appendRadialGridGap n
      (readCompactRadialGrid a n Δ₀ (restrictRadialPrefix s t g),
        g ⟨s + t, mem_Iic.mpr le_rfl⟩, compactWienerMinimum t (compactRadialGap s t g))

theorem measurable_readCompactRadialGrid (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    Measurable (readCompactRadialGrid a n Δ) := by
  induction n with
  | zero =>
    exact (measurable_id.prodMk (measurable_const.prodMk measurable_const)).comp
      (ContinuousMap.measurable_eval _)
  | succ n ih =>
    let Δ₀ : Fin n → ℝ≥0 := fun i => Δ i.castSucc
    let s := radialGridEnd a n Δ₀
    let t := Δ (Fin.last n)
    exact (measurable_appendRadialGridGap n).comp
      (((ih Δ₀).comp (continuous_restrictRadialPrefix s t).measurable).prodMk
        ((ContinuousMap.measurable_eval _).prodMk
          ((measurable_compactWienerMinimum t).comp (measurable_compactRadialGap s t))))

private theorem readCompactRadialGrid_last (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0)
    (g : C(Iic (radialGridEnd a n Δ), ℝ)) :
    lastRadialGridHeight n (readCompactRadialGrid a n Δ g) =
      g ⟨radialGridEnd a n Δ, mem_Iic.mpr le_rfl⟩ := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [lastRadialGridHeight, readCompactRadialGrid, appendRadialGridGap, Fin.snoc_last]
    rfl

/-- The finite expectation obtained by starting at the original
entrance density and applying one actual radial gap transition per
physical gap. -/
def radialGridExpectation (a : ℝ≥0) : (n : ℕ) → (Fin n → ℝ≥0) →
    (RadialGridData n → ℝ≥0∞) → ℝ≥0∞
  | 0, _, F => ∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (2 * x ^ 2 / (a : ℝ)) * gaussianPDF 0 a x) *
      F (firstRadialGridData x)
  | n + 1, Δ, F =>
    radialGridExpectation a n (fun i => Δ i.castSucc)
      (radialGapIntegral (Δ (Fin.last n)) (lastRadialGridHeight n) (F ∘ appendRadialGridGap n))

/-- The actual finite radial readout has exactly the iterated
entrance-and-gap measure, for arbitrary Borel tests of all the recorded
heights and all the actual minima. -/
theorem original_radialWiener_finiteGrid_lintegral (a : ℝ≥0) (ha : 0 < a)
    (n : ℕ) (Δ : Fin n → ℝ≥0) (hΔ : ∀ i, 0 < Δ i) (F : RadialGridData n → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ B, F (readCompactRadialGrid a n Δ
        (wienerPast (radialGridEnd a n Δ) (radialWiener B))) ∂radialWienerCoordinatesLaw) =
      radialGridExpectation a n Δ F := by
  induction n with
  | zero =>
    let f := F ∘ firstRadialGridData
    have hf : Measurable f :=
      hF.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    have hRead : Measurable (fun B => radialWiener B a) :=
      (ContinuousMap.measurable_eval a).comp measurable_radialWiener
    have hDensity : Measurable
        (fun x : ℝ => ENNReal.ofReal (2 * x ^ 2 / (a : ℝ)) * gaussianPDF 0 a x) :=
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (2 * x ^ 2 / (a : ℝ)))).mul
        (measurable_gaussianPDF _ _)
    change (∫⁻ B, f (radialWiener B a) ∂radialWienerCoordinatesLaw) = _
    rw [← lintegral_map hf hRead, original_radialWiener_entrance a ha,
      lintegral_withDensity_eq_lintegral_mul _ hDensity hf]
    rfl
  | succ n ih =>
    let Δ₀ : Fin n → ℝ≥0 := fun i => Δ i.castSucc
    let s := radialGridEnd a n Δ₀
    let t := Δ (Fin.last n)
    have hs : 0 < s := radialGridEnd_pos a ha n Δ₀
    have ht : 0 < t := hΔ _
    let read := readCompactRadialGrid a n Δ₀
    have hRead : Measurable read := measurable_readCompactRadialGrid a n Δ₀
    let f (p : C(Iic s, ℝ) × (ℝ × ℝ)) := F (appendRadialGridGap n (read p.1, p.2))
    have hf : Measurable f := hF.comp ((measurable_appendRadialGridGap n).comp
      ((hRead.comp measurable_fst).prodMk measurable_snd))
    let x (g : C(Iic s, ℝ)) := g ⟨s, mem_Iic.mpr le_rfl⟩
    have hStep := original_radialWiener_compactHistory_gap_lintegral s t hs ht f hf
    have hReadLeft (B : RadialWienerCoordinates) :
        F (readCompactRadialGrid a (n + 1) Δ
          (wienerPast (radialGridEnd a (n + 1) Δ) (radialWiener B))) =
          f (wienerPast s (radialWiener B), radialWiener B (s + t),
            compactWienerMinimum t (radialWienerGap s t B)) := rfl
    refine (lintegral_congr hReadLeft).trans (hStep.trans ?_)
    let G := F ∘ appendRadialGridGap n
    let g := radialGapIntegral t (lastRadialGridHeight n) G
    have hG : Measurable G := hF.comp (measurable_appendRadialGridGap n)
    have hg : Measurable g :=
      measurable_radialGapIntegral t (lastRadialGridHeight n)
        (measurable_lastRadialGridHeight n) G hG
    have heq (B : RadialWienerCoordinates) :
        radialGapIntegral t x f (wienerPast s (radialWiener B)) =
          g (read (wienerPast s (radialWiener B))) := by
      have hEnd : lastRadialGridHeight n (read (wienerPast s (radialWiener B))) =
          x (wienerPast s (radialWiener B)) := readCompactRadialGrid_last a n Δ₀ _
      change radialGapIntegral t x f (wienerPast s (radialWiener B)) =
        radialGapIntegral t (lastRadialGridHeight n) G (read (wienerPast s (radialWiener B)))
      unfold radialGapIntegral
      rw [hEnd]
      rfl
    exact (lintegral_congr heq).trans (ih Δ₀ (fun i => hΔ i.castSucc) g hg)

/-- Every finite grid on the actual pinned bridge has the same exact
iteration, tilted by the original heat at the last observed height. -/
theorem original_pinnedRadial_finiteGrid_lintegral (a : ℝ≥0) (ha : 0 < a)
    (n : ℕ) (Δ : Fin n → ℝ≥0) (hΔ : ∀ i, 0 < Δ i) (u : ℝ≥0) (hu : 0 < u)
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    let s := radialGridEnd a n Δ
    let H (y : ℝ) := (radialPinningHeat (s + u) 0)⁻¹ * radialPinningHeat u y
    (∫⁻ B, F (readCompactRadialGrid a n Δ
        (restrictRadialPrefix s u (wienerCompactPinnedRadius (s + u) B)))
      ∂radialWienerCoordinatesLaw) =
      radialGridExpectation a n Δ (fun p => H (lastRadialGridHeight n p) * F p) := by
  intro s H
  let read := readCompactRadialGrid a n Δ
  let f := F ∘ read
  let b (B : RadialWienerCoordinates) := restrictRadialPrefix s u (wienerCompactPinnedRadius (s + u) B)
  let w (B : RadialWienerCoordinates) := wienerPast s (radialWiener B)
  let P := radialWienerCoordinatesLaw
  let x (g : C(Iic s, ℝ)) := g ⟨s, mem_Iic.mpr le_rfl⟩
  have hs : 0 < s := radialGridEnd_pos a ha n Δ
  have hH : Measurable H := measurable_const.mul (measurable_radialPinningHeat u)
  have hx : Measurable x := ContinuousMap.measurable_eval _
  have hb : Measurable b := (continuous_restrictRadialPrefix s u).measurable.comp
    (measurable_wienerCompactPinnedRadius (s + u))
  have hw : Measurable w := (measurable_wienerPast s).comp measurable_radialWiener
  have hf : Measurable f := hF.comp (measurable_readCompactRadialGrid a n Δ)
  have hLaw : P.map b = (P.map w).withDensity (H ∘ x) :=
    original_pinnedRadial_prefix_law s u hs hu
  change (∫⁻ B, f (b B) ∂P) = _
  rw [← lintegral_map hf hb, hLaw, lintegral_withDensity_eq_lintegral_mul _ (hH.comp hx) hf,
    lintegral_map ((hH.comp hx).mul hf) hw]
  let g (p : RadialGridData n) := H (lastRadialGridHeight n p) * F p
  have hg : Measurable g := (hH.comp (measurable_lastRadialGridHeight n)).mul hF
  refine Eq.trans ?_ (original_radialWiener_finiteGrid_lintegral a ha n Δ hΔ g hg)
  apply lintegral_congr
  intro B
  change H (x (w B)) * F (read (w B)) =
    H (lastRadialGridHeight n (read (w B))) * F (read (w B))
  rw [readCompactRadialGrid_last]

end WP.V5.Brownian.MeasuredReroot
