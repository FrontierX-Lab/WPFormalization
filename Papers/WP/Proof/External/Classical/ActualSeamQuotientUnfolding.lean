import Papers.WP.Proof.Local.GenuineCutModuli.ActualMeasuredCutSubgroupUnfolding
import Papers.WP.Proof.External.Classical.ActualPositiveSeamStrip

/-! A single measured quotient and the stabilizer of a marked seam.
The finite factor and the twist length are derived from its action. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

open Set Function MeasureTheory WP.V5.BoundaryRelabelProposal
open scoped ENNReal

variable {K X Q : Type*} [Group K] [MulAction K X] [MeasurableSpace X] [MeasurableSpace Q]

/-- A coordinate map on the marked space and the actual stabilizer action.
Only the shift in the twist coordinate can depend on the finite sheet. -/
structure SeamChart (μ : Measure X) (H : Subgroup K) (m : ℕ) where
  coord : X → ℝ × ℝ
  measure : MeasurePreserving coord μ positiveSeamPlane
  positive : ∀ x, 0 < (coord x).1
  sheets : Fin m × ℤ ≃ H
  shift : X → Fin m → ℝ
  twist : ∀ x i n, coord (sheets (i, n) • x) =
    ((coord x).1, shift x i + n * (coord x).1)

variable {μ : Measure X} {H : Subgroup K} {m : ℕ}

theorem SeamChart.length_invariant (C : SeamChart μ H m) (h : H) (x : X) :
    (C.coord (h • x)).1 = (C.coord x).1 := by
  obtain ⟨⟨i, n⟩, rfl⟩ := C.sheets.surjective h
  rw [C.twist]

theorem SeamChart.normalized (C : SeamChart μ H m) (hm : 0 < m) (x : X) :
    ∑' h : H, seamStripWeight m (C.coord (h • x)) = 1 :=
  seamStripWeight_sum hm C.sheets (fun h => C.coord (h • x)) _ (C.positive x)
    (C.shift x) (C.twist x)

variable [Countable K] (ν : Measure Q)

/-- The marked atlas together with a measurable representative for each orbit. -/
structure SeamQuotient (K : Type*) [Group K] [Countable K] [MulAction K X]
    (μ : Measure X) (ν : Measure Q) where
  proj : X → Q
  sectionMap : Q → X
  proj_meas : Measurable proj
  section_meas : Measurable sectionMap
  rightInv : RightInverse sectionMap proj
  orbits : ∀ x y, proj x = proj y ↔ ∃ k : K, k • x = y
  invariant : ∀ k : K, MeasurePreserving (fun x : X => k • x) μ μ
  atlas : MeasuredOrbitCharts K μ proj ν

variable {ν}

/-- Integrate a single orbit of seams. The index of the stabilizer may be infinite. -/
theorem seam_orbit_integral (A : SeamQuotient K μ ν) (C : SeamChart μ H m)
    (hm : 0 < m) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, ∑' c : K ⧸ H, f (C.coord (c.out⁻¹ • A.sectionMap q)).1 ∂ν) =
      ∫⁻ l in Ioi (0 : ℝ), f l * (m : ℝ≥0∞)⁻¹ * ENNReal.ofReal l := by
  have h := measuredOrbitCharts_lintegral_coset_weight μ ν A.proj A.sectionMap
    A.proj_meas A.section_meas A.rightInv A.orbits A.invariant A.atlas H
    (fun x => f (C.coord x).1) (fun x => seamStripWeight m (C.coord x))
    (hf.comp C.measure.measurable.fst) ((measurable_seamStripWeight m).comp C.measure.measurable)
    (fun h x => congrArg f (C.length_invariant h x)) (C.normalized hm)
  refine h.trans (Eq.trans ?_ (lintegral_seamStripWeight m f hf))
  exact C.measure.lintegral_comp
    (show Measurable (fun p : ℝ × ℝ => f p.1 * seamStripWeight m p) from
      (hf.comp measurable_fst).mul (measurable_seamStripWeight m))

end WP.V5.GenuineChildCut
