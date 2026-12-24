import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyNormalL2

/-! Bilateral L² approach to the curved boundary for a supported Schwartz density. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology SchwartzMap

variable {a b : ℝ}

def schwartzArcDensity (f : 𝓢(ℝ, ℂ)) : RestrictedLineL2 (Icc a b) :=
  restrictLine (Icc a b) (f.toLp 2)

lemma schwartzArcDensity_ae (f : 𝓢(ℝ, ℂ)) :
    (schwartzArcDensity (a := a) (b := b) f : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)] f :=
  (restrictLine_ae (Icc a b) (f.toLp 2 volume)).trans
    (ae_mono Measure.restrict_le_self (f.coeFn_toLp 2 volume))

private lemma extend_schwartzArcDensity (f : 𝓢(ℝ, ℂ)) (hf : ∀ x ∉ Icc a b, f x = 0) :
    extendRestrictedLine measurableSet_Icc (schwartzArcDensity (a := a) (b := b) f) = f.toLp 2 := by
  apply Lp.ext
  have hArc : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b →
      schwartzArcDensity (a := a) (b := b) f x = f x :=
    (ae_restrict_iff' measurableSet_Icc).mp (schwartzArcDensity_ae f)
  filter_upwards [extendRestrictedLine_ae measurableSet_Icc
    (schwartzArcDensity (a := a) (b := b) f), f.coeFn_toLp 2 volume, hArc] with x h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, h₃ hx]
  · rw [indicator_of_notMem hx, hf x hx]

variable (arc : RegularCauchyArc a b)
  (hSlope : ∀ x ∈ Icc a b, arc.chordConstant ≤ ‖arc.derivative x‖)
  (hShort : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
    2 * arc.derivativeConstant * |s - x| ≤ arc.chordConstant)

private lemma normalized_normalRemainderL2_zero (f : RestrictedLineL2 (Icc a b)) :
    cauchyFactor⁻¹ • normalRemainderL2 arc hSlope hShort f 0 = curvedArcRemainderL2 arc f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul cauchyFactor⁻¹ (normalRemainderL2 arc hSlope hShort f 0),
    normalRemainderL2_ae arc hSlope hShort f 0, curvedArcRemainderL2_ae arc f] with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]
  simp only [curvedCauchyNormalRemainder_zero]

/-- The upper straight contribution and the displaced curved remainder. -/
def supportedUpperCurvedArcAtHeight (f : 𝓢(ℝ, ℂ)) (y : ℝ) : RestrictedLineL2 (Icc a b) :=
  restrictLine (Icc a b) (upperCauchyAtHeight y (f.toLp 2)) +
    cauchyFactor⁻¹ • normalRemainderL2 arc hSlope hShort (schwartzArcDensity f) y

/-- The lower straight contribution and the displaced curved remainder. -/
def supportedLowerCurvedArcAtDepth (f : 𝓢(ℝ, ℂ)) (y : ℝ) : RestrictedLineL2 (Icc a b) :=
  restrictLine (Icc a b) (lowerCauchyAtDepth y (f.toLp 2)) +
    cauchyFactor⁻¹ • normalRemainderL2 arc hSlope hShort (schwartzArcDensity f) (-y)

private lemma positive_nhds_le_punctured : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
  nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)

private lemma neg_tendsto_punctured :
    Tendsto (fun y : ℝ => -y) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  have hCont : ContinuousWithinAt (fun y : ℝ => -y) (Ioi 0) 0 :=
    continuous_neg.continuousAt.continuousWithinAt
  have hMaps : MapsTo (fun y : ℝ => -y) (Ioi 0) ({0} : Set ℝ)ᶜ :=
    fun y hy => neg_ne_zero.mpr (ne_of_gt hy)
  simpa only [neg_zero] using hCont.tendsto_nhdsWithin hMaps

/-- The upper displaced family converges to the actual curved upper trace in L². -/
theorem tendsto_supportedUpperCurvedArcAtHeight (f : 𝓢(ℝ, ℂ))
    (hf : ∀ x ∉ Icc a b, f x = 0) :
    Tendsto (supportedUpperCurvedArcAtHeight arc hSlope hShort f) (𝓝[>] (0 : ℝ))
      (𝓝 (upperCurvedArcCauchyProjection arc (schwartzArcDensity f))) := by
  have hLine := (lipschitz_restrictLine (Icc a b)).continuous.continuousAt.tendsto.comp
    ((upperCauchyAtHeight_tendsto (f.toLp 2)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hRest := ((tendsto_normalRemainderL2 arc hSlope hShort (schwartzArcDensity f)).mono_left
    positive_nhds_le_punctured).const_smul (cauchyFactor⁻¹)
  have h := hLine.add hRest
  rw [normalized_normalRemainderL2_zero arc hSlope hShort] at h
  unfold supportedUpperCurvedArcAtHeight upperCurvedArcCauchyProjection
    upperRestrictedLineCauchyProjection
  rw [extend_schwartzArcDensity f hf]
  exact h

/-- The lower displaced family converges to the actual curved lower trace in L². -/
theorem tendsto_supportedLowerCurvedArcAtDepth (f : 𝓢(ℝ, ℂ))
    (hf : ∀ x ∉ Icc a b, f x = 0) :
    Tendsto (supportedLowerCurvedArcAtDepth arc hSlope hShort f) (𝓝[>] (0 : ℝ))
      (𝓝 (lowerCurvedArcCauchyProjection arc (schwartzArcDensity f))) := by
  have hLine := (lipschitz_restrictLine (Icc a b)).continuous.continuousAt.tendsto.comp
    ((lowerCauchyAtDepth_tendsto (f.toLp 2)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hRest := ((tendsto_normalRemainderL2 arc hSlope hShort (schwartzArcDensity f)).comp
    neg_tendsto_punctured).const_smul (cauchyFactor⁻¹)
  have h := hLine.add hRest
  rw [normalized_normalRemainderL2_zero arc hSlope hShort] at h
  unfold supportedLowerCurvedArcAtDepth lowerCurvedArcCauchyProjection
    lowerRestrictedLineCauchyProjection
  rw [extend_schwartzArcDensity f hf]
  exact h

end WP.Analysis.PainleveCauchyActual
