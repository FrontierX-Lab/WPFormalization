import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.IntensityCDF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.WP.Proof.Probability.PoissonProcessExistence

/-! The original limiting intensity (16.4) on the positive moving deficit
carrier, with exact upper tails and half-open interval masses. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.HeckeScalarProof

open Set MeasureTheory Real
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.SharpCountMatching
open scoped ENNReal _root_.Topology

/-- The actual $(0,∞)$ carrier in (16.4). -/
abbrev EdgeDeficit := ↥(Ioi (0:ℝ))

instance : LocallyCompactSpace EdgeDeficit :=
  (isOpen_Ioi : IsOpen (Ioi (0:ℝ))).isLocallyClosed.locallyCompactSpace

/-- The original $(16.4)$ intensity $κ₀ x^{-2}dx$. -/
def movingEdgeIntensity : Measure EdgeDeficit :=
  (volume.comap (Subtype.val : EdgeDeficit → ℝ)).withDensity
    (fun x => ENNReal.ofReal (edgeIntensityConstant/x.val^2))

private theorem movingEdgeIntensity_map : Measure.map (Subtype.val : EdgeDeficit → ℝ) movingEdgeIntensity =
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (edgeIntensityConstant/x^2)) :=
  weighted_positive_subtype_map (fun x => ENNReal.ofReal (edgeIntensityConstant/x^2))

/-- Closed original upper-tail mass of (16.4). -/
theorem movingEdgeIntensity_upper_tail (a : ℝ) (ha : 0 < a) :
    movingEdgeIntensity {x : EdgeDeficit | a ≤ x.val} = ENNReal.ofReal (edgeIntensityConstant/a) := by
  have hκ : 0 ≤ edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  let f (x : ℝ) := edgeIntensityConstant/x^2
  have hI (x : ℝ) (hx : x ∈ Ioi a) : x ^ (-2:ℝ) = 1/x^2 := by
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg (ha.trans hx).le,Real.rpow_two,one_div]
  have hInt : IntegrableOn f (Ici a) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (f := f)).mpr
    have hPow := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).congr_fun hI measurableSet_Ioi
    change Integrable f ((volume : Measure ℝ).restrict (Ioi a))
    simpa only [f,one_div,div_eq_mul_inv,one_mul] using hPow.const_mul edgeIntensityConstant
  have hTail : (∫ x in Ici a, f x) = edgeIntensityConstant/a := by
    rw [integral_Ici_eq_integral_Ioi]
    calc
      _ = edgeIntensityConstant * (∫ x in Ioi a, x^(-2:ℝ)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change f x = edgeIntensityConstant*x^(-2:ℝ)
        rw [hI x hx]
        simp only [f,div_eq_mul_inv,one_mul]
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
        norm_num [Real.rpow_neg_one,div_eq_mul_inv]
  calc
    _ = Measure.map (Subtype.val : EdgeDeficit → ℝ) movingEdgeIntensity (Ici a) :=
      (Measure.map_apply measurable_subtype_coe measurableSet_Ici).symm
    _ = ∫⁻ x in Ici a, ENNReal.ofReal (f x) ∂((volume : Measure ℝ).restrict (Ioi 0)) := by
      rw [movingEdgeIntensity_map,withDensity_apply _ measurableSet_Ici]
    _ = ∫⁻ x in Ici a, ENNReal.ofReal (f x) := by
      have hsub : Ici a ⊆ Ioi (0:ℝ) := fun _ hx => ha.trans_le hx
      rw [Measure.restrict_restrict_of_subset (μ := volume) hsub]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun x => div_nonneg hκ (sq_nonneg x)),hTail]

/-- Compact deficit windows stay a positive distance from zero, so the
infinite intensity has finite mass on each compact subset of its carrier. -/
instance : IsFiniteMeasureOnCompacts movingEdgeIntensity where
  lt_top_of_isCompact := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hNe
    · simp
    obtain ⟨x,hx⟩ := (hK.image (continuous_subtype_val : Continuous (Subtype.val : EdgeDeficit → ℝ))).exists_isLeast
      (hNe.image (Subtype.val : EdgeDeficit → ℝ))
    obtain ⟨u,_,rfl⟩ := hx.1
    have hLe : K ⊆ {v : EdgeDeficit | u.val ≤ v.val} := fun v hv => hx.2 ⟨v,hv,rfl⟩
    exact (measure_mono hLe).trans_lt (by rw [movingEdgeIntensity_upper_tail u.val u.property]; exact ENNReal.ofReal_lt_top)

/-- Exact half-open interval intensity, matching the normalization of the
literal physical Campbell limit. -/
theorem movingEdgeIntensity_half_open_interval (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    movingEdgeIntensity.real {x : EdgeDeficit | a ≤ x.val ∧ x.val < b} =
      edgeIntensityConstant/a-edgeIntensityConstant/b := by
  have hb := ha.trans_le hab
  have hκ : 0 ≤ edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have he : {x : EdgeDeficit | a ≤ x.val ∧ x.val < b} =
      {x : EdgeDeficit | a ≤ x.val} \ {x : EdgeDeficit | b ≤ x.val} := by
    ext x
    simp only [Set.mem_sdiff,mem_ofPred_eq,not_le]
  have h₁ : movingEdgeIntensity.real {x : EdgeDeficit | a ≤ x.val} = edgeIntensityConstant/a := by
    rw [measureReal_def,movingEdgeIntensity_upper_tail a ha,ENNReal.toReal_ofReal (div_nonneg hκ ha.le)]
  have h₂ : movingEdgeIntensity.real {x : EdgeDeficit | b ≤ x.val} = edgeIntensityConstant/b := by
    rw [measureReal_def,movingEdgeIntensity_upper_tail b hb,ENNReal.toReal_ofReal (div_nonneg hκ hb.le)]
  have hsub : {x : EdgeDeficit | b ≤ x.val} ⊆ {x : EdgeDeficit | a ≤ x.val} := fun _ hx => hab.trans hx
  have hm : MeasurableSet {x : EdgeDeficit | b ≤ x.val} := measurableSet_le measurable_const measurable_subtype_coe
  have hfin : movingEdgeIntensity {x : EdgeDeficit | a ≤ x.val} ≠ ⊤ := by
    rw [movingEdgeIntensity_upper_tail a ha]
    exact ENNReal.ofReal_ne_top
  rw [he,measureReal_sdiff (μ := movingEdgeIntensity) hsub hm hfin,h₁,h₂]

/-- The original Poisson law with intensity (16.4). -/
noncomputable def movingEdgePoissonLaw : ProbabilityMeasure (WP.Probability.PointMeasure EdgeDeficit) :=
  WP.Probability.poissonPointProcessLaw movingEdgeIntensity

theorem movingEdgePoissonLaw_isPoisson :
    WP.Probability.IsPoissonPointProcessLaw EdgeDeficit movingEdgeIntensity movingEdgePoissonLaw :=
  WP.Probability.poissonPointProcessLaw_isPoisson movingEdgeIntensity

end WP.V5.Spectral.HeckeScalarProof
