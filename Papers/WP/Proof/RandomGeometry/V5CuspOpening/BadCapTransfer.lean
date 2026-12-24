import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualWPMixture
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningGeometricHeight

/-! The same-cap transfer in (P.3). The old cutoff and geometric height
screens are combined by a union bound. The positive Delaunay chart remainder
contributes exactly the original quadratic volume loss. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set MeasureTheory
open scoped ENNReal

universe u v w y

namespace WP.V5.CuspOpening
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.DenseGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

variable {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

private theorem opened_cap_bad_bound_from_height (hN : 1 ≤ N)
    (D : ClassicalFiniteWPDictionary B N hs W F) (L : ℝ)
    {Y : Type*} [MeasurableSpace Y]
    (opening : G.Moduli 0 (N+2) (fun _ => 0) → Y) (hF : Measurable opening)
    (ν : Measure Y) (hFinite : ν univ ≠ ⊤)
    (hDom : Measure.map opening (G.wpMeasure 0 (N+2) (fun _ => 0)) ≤ ν)
    (hDefect : 0 ≤ 1-cuspVolume G 0 (N+2)/(ν univ).toReal ∧
      1-cuspVolume G 0 (N+2)/(ν univ).toReal ≤ L^2/16)
    (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set Y) (hBad : MeasurableSet bad)
    (p h : ℝ) (hp : 0 ≤ p)
    (hOld : wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p)
    (hOpen : opening ⁻¹' bad ⊆
      oldBad ∪ {X | h < originalWPNormalizedTileHeight D X})
    (C : ℝ) (hC : 0 ≤ C)
    (hHeight : wpProbability G 0 (N+2) {X | h < originalWPNormalizedTileHeight D X} ≤
      ENNReal.ofReal (C/h^2)) :
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+L^2/16) := by
  obtain ⟨R,hR,hDecomp⟩ := actual_wp_opening_probability_mixture_of_dominated (hs:=hs) hN
    opening hF ν hFinite hDom
  let q := cuspVolume G 0 (N+2) / (ν univ).toReal
  change (ν univ)⁻¹ • ν = ENNReal.ofReal q •
    Measure.map opening (wpProbability G 0 (N+2)) + ENNReal.ofReal (1-q) • R at hDecomp
  have hq : q ≤ 1 := by
    have h' : 0 ≤ 1-q := hDefect.1
    linarith
  have hLoss : 1-q ≤ L^2/16 := hDefect.2
  let μ := wpProbability G 0 (N+2)
  have hUnion : μ (opening ⁻¹' bad) ≤
      ENNReal.ofReal p + ENNReal.ofReal (C/h^2) :=
    (measure_mono hOpen).trans ((measure_union_le _ _).trans
      (add_le_add hOld hHeight))
  have hSize : R bad ≤ 1 := (measure_mono (subset_univ _)).trans hR.measure_univ.le
  change ((ν univ)⁻¹ • ν) bad ≤ _
  rw [hDecomp,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply hF hBad]
  calc
    _ ≤ 1*(ENNReal.ofReal p+ENNReal.ofReal (C/h^2)) + ENNReal.ofReal (L^2/16)*1 := by
      exact add_le_add (mul_le_mul' ((ENNReal.ofReal_le_ofReal hq).trans_eq ENNReal.ofReal_one) hUnion)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hLoss) hSize)
    _ = _ := by
      rw [one_mul,mul_one,← ENNReal.ofReal_add hp (by positivity),
        ← ENNReal.ofReal_add (add_nonneg hp (by positivity)) (by positivity)]

/-- The numerical cutoff-failure estimate uses only domination of the
opened degree-one contribution on the same original positive law. -/
theorem actual_opened_cap_bad_probability_of_dominated :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Y : Type y) [MeasurableSpace Y] (N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (L : ℝ) (opening : G.Moduli 0 (N+2) (fun _ => 0) → Y), Measurable opening →
    ∀ (ν : Measure Y), ν univ ≠ ⊤ →
    Measure.map opening (G.wpMeasure 0 (N+2) (fun _ => 0)) ≤ ν →
    (0 ≤ 1-cuspVolume G 0 (N+2)/(ν univ).toReal ∧
      1-cuspVolume G 0 (N+2)/(ν univ).toReal ≤ L^2/16) →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set Y),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    opening ⁻¹' bad ⊆
      oldBad ∪ {X | h < originalWPNormalizedTileHeight D X} →
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+L^2/16) := by
  obtain ⟨C,hC,hHeight⟩ := original_wp_normalized_tile_height_tail (A:=A)
  refine ⟨C,hC,?_⟩
  intro Y _ N hN B hs W F D L opening hF ν hFinite hDom hDefect oldBad bad hBad p h hp hh hOld hOpen
  exact opened_cap_bad_bound_from_height (by omega) D L opening hF ν hFinite hDom
    hDefect oldBad bad hBad p h hp hOld hOpen C hC.le (hHeight N hN B hs W F D h hh)

/-- The same height and old-cutoff bound holds after reconstruction
into the genuine target fibre. Its own length-volume ratio controls
the remainder of the mixture. -/
theorem actual_opened_cap_bad_probability_on :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Y : Type y) [MeasurableSpace Y] (N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (L : ℝ) (realize : PositiveOpeningCode N → Y), Measurable realize →
    ∀ (ν : Measure Y), ν univ ≠ ⊤ →
    Measure.map realize (positiveOpeningMeasure N L) = ν →
    (0 ≤ 1-cuspVolume G 0 (N+2)/(ν univ).toReal ∧
      1-cuspVolume G 0 (N+2)/(ν univ).toReal ≤ L^2/16) →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0))) (bad : Set Y),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    (openActualWPCusp D realize) ⁻¹' bad ⊆
      oldBad ∪ {X | h < originalWPNormalizedTileHeight D X} →
    (ν univ)⁻¹ * ν bad ≤ ENNReal.ofReal (p+C/h^2+L^2/16) := by
  obtain ⟨C,hC,hBound⟩ := actual_opened_cap_bad_probability_of_dominated (A:=A)
  refine ⟨C,hC,?_⟩
  intro Y _ N hN B hs W F D L realize hRealize ν hFinite hPositive
  exact hBound Y N hN B hs W F D L (openActualWPCusp D realize)
    (open_actual_wp_cusp_measurable D realize hRealize) ν hFinite
    (actual_wp_opening_raw_dominated_of_positive_chart D realize hRealize ν hPositive)

/-- For the true normalized cap interior law, failure of the transplanted
cutoff is bounded by the old cutoff failure, the physical tile-height
tail, and the exact `L²/16` remainder. No independence is used. The
set inclusion is the geometric opening-of-cutoffs step of O.2. -/
theorem actual_opened_cap_bad_probability :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hc)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F)
    (L : ℝ), 0 ≤ L → ∀
    (realize : PositiveOpeningCode N → G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)),
    Measurable realize →
    Measure.map realize (positiveOpeningMeasure N L) = G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L) →
    ∀ (oldBad : Set (G.Moduli 0 (N+2) (fun _ => 0)))
    (bad : Set (G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L))),
    MeasurableSet bad → ∀ (p h : ℝ), 0 ≤ p → 2 ≤ h →
    wpProbability G 0 (N+2) oldBad ≤ ENNReal.ofReal p →
    (openActualWPCusp D realize) ⁻¹' bad ⊆
      oldBad ∪ {X | h < originalWPNormalizedTileHeight D X} →
    oneBoundaryWPProbability G (N+2) L bad ≤ ENNReal.ofReal (p+C/h^2+L^2/16) := by
  obtain ⟨C,hC,hEstimate⟩ := actual_opened_cap_bad_probability_on (A:=A)
  refine ⟨C,hC,?_⟩
  intro N hN B hs W F D L hL realize hRealize hPositive oldBad bad hBad p h hp hh hOld hOpen
  let ν := G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L)
  let q := cuspVolume G 0 (N+2) / (ν univ).toReal
  have hDef := htsphere_boundary_quadratic_remainder_fixed P G (N+2) (by omega) L hL
  have hDefect : 0 ≤ 1-q ∧ 1-q ≤ L^2/16 := ⟨hDef.1,hDef.2.trans_eq (by ring)⟩
  change (ν univ)⁻¹ * ν bad ≤ _
  exact hEstimate _ N hN B hs W F D L realize hRealize ν
    (G.finite_volume 0 (N+2) _ hs (oneBoundaryLengths_nonneg (N+2) L hL))
    hPositive hDefect oldBad bad hBad p h hp hh hOld hOpen

end WP.V5.CuspOpening
