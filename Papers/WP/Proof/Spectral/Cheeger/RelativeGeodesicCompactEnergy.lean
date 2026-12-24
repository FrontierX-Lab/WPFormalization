import Papers.WP.Proof.Geometry.ActualFiniteCutMetricDoubleStructure
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteCutEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLayerCake
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicMedian
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRelaxedCoarea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeChain

/-! The real median argument for the relative perimeter and the literal
weak energy of the actual finite cut. The geometric perimeter bound is
an input to this variational component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups

section Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]

/-- The real Cheeger estimate through the two positive-level coarea
inequalities. The relative perimeter lower bound on half-area levels
is left explicit and is only needed at almost every positive level. -/
theorem median_weak_slope_bound_of_relative_perimeter
    (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X)
    {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ x, |f x| ≤ R) (c : ℝ)
    (hc_plus : μ {x | c < f x} ≤ μ univ / 2)
    (hc_minus : μ {x | f x < c} ≤ μ univ / 2) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hcut_plus : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      let D := {x | t < max (f x - c) 0 ^ 2}
      ∀ hD : MeasurableSet D, h * μ D ≤ perimeter μ D hD (measure_ne_top μ D))
    (hcut_minus : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      let D := {x | t < max (c - f x) 0 ^ 2}
      ∀ hD : MeasurableSet D, h * μ D ≤ perimeter μ D hD (measure_ne_top μ D)) :
    h ^ (2 : ℕ) / 4 * (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≤
      ∫⁻ x, localSlope f x ^ (2 : ℕ) ∂μ := by
  classical
  let P (D : Set X) := if hD : MeasurableSet D then perimeter μ D hD (measure_ne_top μ D) else 0
  let M : ℝ≥0 := Real.toNNReal (R + |c|)
  have hM : (M : ℝ) = R + |c| :=
    Real.coe_toNNReal _ (add_nonneg hR (abs_nonneg _))
  have hm (x : X) : |f x - c| ≤ M := by
    rw [hM]
    exact (abs_sub _ _).trans (add_le_add (hbound x) le_rfl)
  have hbp (x : X) : max (f x - c) 0 ≤ M :=
    max_le (le_trans (le_abs_self _) (hm x)) M.coe_nonneg
  have hbm (x : X) : max (c - f x) 0 ≤ M :=
    max_le (by
      have hx := hm x
      rw [abs_sub_comm] at hx
      exact (le_abs_self _).trans hx) M.coe_nonneg
  let plus : X → ℝ := fun x => max (f x - c) 0 ^ 2
  let minus : X → ℝ := fun x => max (c - f x) 0 ^ 2
  have hLp : LipschitzWith (2 * M * K) plus := lipschitzWith_posPart_sq hf c hbp
  have hLn : LipschitzWith (2 * M * K) minus := by
    have hneg : LipschitzWith K (fun x => -f x) := hf.neg
    exact (by
      simpa only [neg_sub_neg, plus, minus] using
        lipschitzWith_posPart_sq hneg (-c) (fun x => by simpa only [neg_sub_neg] using hbm x))
  have hmeas := hf.continuous.measurable
  let d := localSlope f
  have hd : Measurable d := measurable_localSlope_of_continuous f hf.continuous
  have hmult (p : X → ℝ) (hp : Measurable p) : Measurable (fun x => ENNReal.ofReal (p x) * d x) :=
    hp.ennreal_ofReal.mul hd
  have hmP := hmult (fun x => max (f x - c) 0) ((hmeas.sub measurable_const).max measurable_const)
  have hmN := hmult (fun x => max (c - f x) 0) ((measurable_const.sub hmeas).max measurable_const)
  have hplus := relaxed_perimeter_coarea_le_lipschitz μ x₀ plus hLp
    (hmP.const_mul (2 : ℝ≥0∞))
    (show ∀ᵐ x ∂μ, localSlope plus x ≤ 2 * (ENNReal.ofReal (max (f x - c) 0) * d x) from
      Filter.Eventually.of_forall fun x => by
        simpa only [← mul_assoc] using localSlope_posPart_sq_le hf c x)
  have hminus := relaxed_perimeter_coarea_le_lipschitz μ x₀ minus hLn
    (hmN.const_mul (2 : ℝ≥0∞))
    (show ∀ᵐ x ∂μ, localSlope minus x ≤ 2 * (ENNReal.ofReal (max (c - f x) 0) * d x) from
      Filter.Eventually.of_forall fun x => by
        simpa only [← mul_assoc] using localSlope_negPart_sq_le hf c x)
  rw [lintegral_const_mul _ hmP] at hplus
  rw [lintegral_const_mul _ hmN] at hminus
  have hPp (t : ℝ) : P {x | t < plus x} = perimeter μ {x | t < plus x}
      (measurableSet_lt measurable_const hLp.continuous.measurable) (measure_ne_top μ _) :=
    dite_eq_left (measurableSet_lt measurable_const hLp.continuous.measurable)
  have hPn (t : ℝ) : P {x | t < minus x} = perimeter μ {x | t < minus x}
      (measurableSet_lt measurable_const hLn.continuous.measurable) (measure_ne_top μ _) :=
    dite_eq_left (measurableSet_lt measurable_const hLn.continuous.measurable)
  have hfinite : (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal ((M : ℝ) ^ 2) * μ univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
    rw [← lintegral_const]
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal
      (sq_le_sq.mpr ((hm x).trans_eq (abs_of_nonneg M.coe_nonneg).symm))
  let P' D := max (h * μ D) (P D)
  apply median_cheeger_of_relative_coarea μ P' hmeas hd.aemeasurable c hc_plus hc_minus hh
    (fun _ _ _ => le_max_left _ _) hfinite
  · change (∫⁻ t in Ioi (0 : ℝ), P' {x | t < plus x}) ≤ _
    refine (lintegral_congr_ae (hcut_plus.mono fun t ht => ?_)).trans_le hplus
    rw [show P' {x | t < plus x} = max (h * μ {x | t < plus x}) (P {x | t < plus x})
      from rfl, hPp]
    exact max_eq_right (ht (measurableSet_lt measurable_const hLp.continuous.measurable))
  · change (∫⁻ t in Ioi (0 : ℝ), P' {x | t < minus x}) ≤ _
    refine (lintegral_congr_ae (hcut_minus.mono fun t ht => ?_)).trans_le hminus
    rw [show P' {x | t < minus x} = max (h * μ {x | t < minus x}) (P {x | t < minus x})
      from rfl, hPn]
    exact max_eq_right (ht (measurableSet_lt measurable_const hLn.continuous.measurable))

end Metric

section FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (cuts : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ cuts, InjOn
    (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ cuts, ∀ d ∈ cuts, c ≠ d →
    Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (base : ℍ) (hbase : base ∈ cutOpen Δ cuts)

local notation "Γ" => pieceGroup Δ cuts base
local notation "C" => pieceDomain Δ cuts base
local notation "μ" => canonicalArea Γ C
local notation "hI" => pieceDomain_interior_nonempty Δ cuts base hbase

include hf hs hd in
/-- Compact real Lipschitz tests with C¹ interior lifts satisfy the
median estimate in the original weak energy on the same finite cut. -/
theorem finiteCut_c1_compact_median_weak_energy_bound
    {f : Space Γ C → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (hcompact : HasCompactSupport f)
    (hsmooth : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun p => (f p : ℂ))) (planeInterior C))
    {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hcut_plus : ∀ c : ℝ, μ {x | c < f x} ≤ μ univ / 2 →
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        let D := {x | t < max (f x - c) 0 ^ 2}
        ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤, h * μ D ≤ perimeter μ D hD hfin)
    (hcut_minus : ∀ c : ℝ, μ {x | f x < c} ≤ μ univ / 2 →
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        let D := {x | t < max (c - f x) 0 ^ 2}
        ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤, h * μ D ≤ perimeter μ D hD hfin) :
    ∃ c : ℝ, μ {x | c < f x} ≤ μ univ / 2 ∧ μ {x | f x < c} ≤ μ univ / 2 ∧
      h ^ (2 : ℕ) / 4 * (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≤
        domainWeakEnergy Γ C hI (fun p => (f p : ℂ)) := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf cuts hs hd base hbase).finite_area⟩
  obtain ⟨R, hR⟩ := hcompact.exists_bound_of_continuous hLip.continuous
  have hB (x : Space Γ C) : |f x| ≤ max R 0 := by
    rw [← Real.norm_eq_abs]
    exact (hR x).trans (le_max_left _ _)
  obtain ⟨c, hc_minus, hc_plus⟩ :=
    measurable_exists_finite_measure_median μ hLip.continuous.measurable
  refine ⟨c, hc_plus, hc_minus, ?_⟩
  have hmedian := median_weak_slope_bound_of_relative_perimeter μ
    ((finiteCutQuotientSurface Δ hf cuts hs hd base hbase).project base)
    hLip (le_max_right R 0) hB c hc_plus hc_minus hh
    ((hcut_plus c hc_plus).mono fun _ ht hD => ht hD (measure_ne_top μ _))
    ((hcut_minus c hc_minus).mono fun _ ht hD => ht hD (measure_ne_top μ _))
  exact hmedian.trans_eq
    (finiteCut_lintegral_localSlope_sq_eq_weakEnergy Δ hf cuts hs hd base hbase
      f hLip.continuous hsmooth)

end FiniteCut

end WP.Spectral.RelativeGeodesic
