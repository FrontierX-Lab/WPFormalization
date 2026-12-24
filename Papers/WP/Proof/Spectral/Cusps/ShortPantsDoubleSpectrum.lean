import Papers.WP.Proof.Geometry.ActualFiniteCutGaussBonnet
import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualCount
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.LowSpectrum

/-! The already registered full small-spectrum estimate on the actual
double of a short pants piece leaves one positive slot below 1/4. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.RegularizedHeat

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- On the actual canonical complete double, the already registered
full point-count bound includes its literal constant mode. -/
theorem actual_short_pants_double_positive_point_count_le_one
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1) :
    let := finiteCutEven_discrete Δ F hs hd z hz
    let := finiteCutEven_free Δ F hs hd z hz
    ∀ (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph E))
      (t : ℝ), t < 1/4 →
      pointSpectralMeasure (ActualOperator.laplacian E hG) (Ioc 0 t) ≤ 1 := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  dsimp only
  intro hG t ht
  let μ := pointSpectralMeasure (ActualOperator.laplacian E hG)
  have hm := finiteCutEven_finite_area Δ hf F hs hd z hz
  let : IsFiniteMeasure (ActualPDE.surfaceArea E) := ⟨lt_top_iff_ne_top.mpr hm⟩
  have hAQ : (Q).area univ = ENNReal.ofReal (2 * Real.pi) := by
    have h := finiteCut_area_betti_euler Δ hf F hs hd z hz
    rw [hχ] at h
    convert h using 1
    norm_num
  have hAE : OrbitSurface.area E univ = 2 * ENNReal.ofReal (2 * Real.pi) := by
    change (finiteCutEvenComplete Δ hf F hs hd z hz).area univ = _
    rw [finiteCutEven_area_nonempty Δ hf F hs hd z hz hB, hAQ]
  have hD : μ (Ico 0 (1/4)) ≤ 2 := by
    have h := ResidualFiniteCount.actual_topological_count_area E hG hm
      (Classical.actual_full_small_point_count E hG)
    change μ (Ico 0 (1/4)) ≤ _ at h
    rw [hAE, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have he : (2 : ℝ≥0∞).toReal * (2 * Real.pi) / (2 * Real.pi) = 2 := by
      rw [ENNReal.toReal_ofNat]
      exact mul_div_cancel_right₀ 2 (by positivity : 2 * Real.pi ≠ 0)
    simpa only [he, ENNReal.ofReal_ofNat] using h
  have hConst : 1 ≤ μ {0} := by
    have h := congrArg (fun ν : Measure ℝ => ν {0})
      (SignedIntegrals.actual_point_spectrum_restrict_subquarter E hG)
    change (μ.restrict (Ico 0 (1/4))) {0} = _ at h
    rw [Measure.restrict_apply (measurableSet_singleton 0),
      inter_eq_left.mpr (singleton_subset_iff.mpr (by norm_num)),
      Measure.add_apply, Measure.dirac_apply_of_mem (mem_singleton 0)] at h
    exact (le_self_add : (1 : ℝ≥0∞) ≤ 1 + _).trans_eq h.symm
  have hS : ({0} : Set ℝ) ∪ Ioc 0 t ⊆ Ico 0 (1/4) := by
    intro x hx
    rcases hx with hx | hx
    · rw [mem_singleton_iff.mp hx]
      norm_num
    · exact ⟨hx.1.le, hx.2.trans_lt ht⟩
  have hDis : Disjoint ({0} : Set ℝ) (Ioc 0 t) :=
    disjoint_singleton_left.mpr (fun h => lt_irrefl _ h.1)
  have hSum : 1 + μ (Ioc 0 t) ≤ 2 := calc
    _ ≤ μ {0} + μ (Ioc 0 t) := add_le_add_left hConst _
    _ = μ (({0} : Set ℝ) ∪ Ioc 0 t) := (measure_union hDis measurableSet_Ioc).symm
    _ ≤ 2 := (measure_mono hS).trans hD
  have hFin : μ (Ioc 0 t) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (le_add_self.trans hSum)
  have hReal := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hSum
  rw [ENNReal.toReal_add (by norm_num) hFin, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hReal
  apply (ENNReal.toReal_le_toReal hFin (by norm_num)).mp
  simpa using (show (μ (Ioc 0 t)).toReal ≤ 1 by linarith)

end WP.V5.Spectral.ShortPantsResidual
