import Papers.WP.Proof.RandomGeometry.V5BCNative.UntrimmedGHNonTight
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper

/-! Reading the untrimmed metric ball from the same measured ball. -/
noncomputable section
open Set Metric Filter MeasureTheory GromovHausdorff
open scoped Topology UpperHalfPlane MatrixGroups

namespace WP.V5.MeasuredGeometry

/-- Forget the root and measure without changing the compact metric carrier. -/
def compactGHPToGH : CompactGHP → GHSpace :=
  Quot.lift (fun X : CompactPointedMeasured => toGHSpace X) (by
    intro X Y h
    obtain ⟨e, _, _⟩ := h
    exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩)

private theorem ghDist_le_compactGHP (X Y : CompactPointedMeasured) :
    ghDist X Y ≤ compactGHP X.toPointedMeasured Y.toPointedMeasured := by
  unfold compactGHP
  apply le_csInf (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)
  rintro _ ⟨m, hm, rfl⟩
  let : MetricSpace (X ⊕ Y) := m
  let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  obtain ⟨hinl, hinr⟩ := hm
  apply (ghDist_le_hausdorffDist hinl hinr).trans
  dsimp only [commonAmbientGHPCost]
  exact (le_add_of_nonneg_left dist_nonneg).trans
    (le_add_of_nonneg_right ENNReal.toReal_nonneg)

theorem compactGHPToGH_dist_le (x y : CompactGHP) :
    dist (compactGHPToGH x) (compactGHPToGH y) ≤ compactGHPDistance x y := by
  refine Quot.inductionOn x ?_
  intro X
  refine Quot.inductionOn y ?_
  intro Y
  change ghDist X Y ≤ compactGHPDistance (toCompactGHP X) (toCompactGHP Y)
  have h : compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq X Y
  exact h.symm ▸ ghDist_le_compactGHP X Y

theorem continuous_compactGHPToGH : Continuous compactGHPToGH := by
  let : MetricSpace CompactGHP := CompactProper.compactClassMetric
  change @Continuous CompactGHP GHSpace
    CompactProper.compactClassMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ compactGHPToGH
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  simpa only [NNReal.coe_one, one_mul, CompactProper.compactClassMetric_dist]
    using compactGHPToGH_dist_le x y

end WP.V5.MeasuredGeometry

namespace WP.V5.Brownian
open WP.Geometry.HyperbolicModel WP.V5.MeasuredGeometry

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]

/-- The original compact untrimmed unit ball on the same quotient metric and
chosen locally finite area measure. -/
def actualUntrimmedUnitBallGHP (o : OrbitSurface Γ) (μ : Measure (OrbitSurface Γ))
    [IsLocallyFiniteMeasure μ] (L : ℝ) (hL : 0 < L) : CompactGHP :=
  let X : ProperPointedMeasured :=
    { Carrier := OrbitSurface Γ
      metric := inferInstance
      measurable := inferInstance
      borel := inferInstance
      proper := inferInstance
      locallyFinite := inferInstance
      root := o
      measure := μ }
  compactBallGHP (scaleProper L⁻¹ (inv_pos.mpr hL) 1 X) 1

theorem compactGHPToGH_actual_untrimmed (o : OrbitSurface Γ) (μ : Measure (OrbitSurface Γ))
    [IsLocallyFiniteMeasure μ] (L : ℝ) (hL : 0 < L) :
    compactGHPToGH (actualUntrimmedUnitBallGHP Γ o μ L hL) =
      actualUntrimmedUnitBallGH Γ o L hL := rfl

open WP.Geometry.HyperbolicCusps

omit [DiscreteTopology Γ] in
/-- Reading each same-geometry compact GHP ball measurably suffices for the
untrimmed compact GH law to escape. The finite measure is not used to
discard or identify any point of the metric carrier. -/
theorem original_untrimmed_gh_compact_probability_of_ghp_readout
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Δ : Ω → Subgroup SL(2,ℝ)) [∀ ω, DiscreteTopology (Δ ω)] [∀ ω, IsCancelSMul (Δ ω) ℍ]
    (o : ∀ ω, OrbitSurface (Δ ω)) (ν : ∀ ω, Measure (OrbitSurface (Δ ω)))
    [∀ ω, IsLocallyFiniteMeasure (ν ω)]
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (hInf : ∀ᵐ ω ∂μ, Infinite (ParabolicCuspClass (Δ ω)))
    (hRead : ∀ n, Measurable
      (fun ω => actualUntrimmedUnitBallGHP (Δ ω) (o ω) (ν ω) (L n) (hL n))) :
    ∀ C : Set GHSpace, IsCompact C →
      Tendsto (fun n => μ.real {ω | actualUntrimmedUnitBallGH (Δ ω) (o ω) (L n) (hL n) ∈ C})
        atTop (𝓝 0) := by
  let : MeasurableSpace GHSpace := borel GHSpace
  let : BorelSpace GHSpace := ⟨rfl⟩
  intro C hC
  refine original_untrimmed_unit_balls_compact_probability_zero μ Δ o L hL hScale hInf C hC ?_
  intro n
  have h := hC.isClosed.measurableSet.preimage (continuous_compactGHPToGH.measurable.comp (hRead n))
  simpa only [Set.preimage, Function.comp_def, compactGHPToGH_actual_untrimmed] using h

end WP.V5.Brownian
