import Papers.WP.Proof.Local.ParameterWindowLaw.PlaneMetric
import Papers.WP.Proof.Local.FiniteFactorial.ZeroOrder

/-! The original W.6 density continuity at every real displacement
cutoff and the actual measured hyperbolic-plane endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Topology NNReal
universe v w z

namespace WP.V5.Local.ParameterLaw

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.Factorial.TVProof
open WP.V5.Local.HyperbolicLaw WP.V5.MeasuredGeometry WP.V5.Local.SamplingFamily
open WP.V5.Local.Factorial.ZeroOrder

/-- The same original family has actual factorial TV continuity at every
real displacement cutoff, fixed-radius ball TV and the measured plane limit. -/
theorem original_w6_actual_density_factorial_and_ball_tv
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    (SB : SourceBundle A hc) (W₀ : ClassicalWPSource SB) (S : ClassicalBorderedSlices W₀)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃ η : PositiveDensity → Measure SurfaceGroup,
      (∀ p, IsSurfaceIRS (η p) ∧ AnnealedAt SB C p.val (unframedQuotientLaw C (η p))) ∧
      (∀ p₀ (R : ℝ), 0 ≤ R → ∀ j : ℕ, Tendsto (fun p : PositiveDensity => totalVariationDistance
        (expectedFactorialMeasure ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) j)
        (expectedFactorialMeasure ((η p₀).map (fun Γ => primitiveConfigurationExact Γ R)) j)) (𝓝 p₀) (𝓝 0)) ∧
      (∀ p₀ (r : ℝ≥0), Tendsto (fun p : PositiveDensity => totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (η p)) r)
        (ballLaw C (unframedQuotientLaw C (η p₀)) r)) (𝓝 p₀) (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun p : PositiveDensity => totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (η p)) r)
        (Measure.dirac (compactBallGHP actualH2Pointed r))) planeParameterFilter (𝓝 0) := by
  obtain ⟨L,_,η,hData,hContinuity,_,_⟩ := exists_actual_parameter_family_real_windows SB W₀ S T MI C
  let hIRS (p : PositiveDensity) := (hData p).1
  let hA (p : PositiveDensity) := (hData p).2.1
  let hProb (p : PositiveDensity) : IsProbabilityMeasure (η p) := (hIRS p).1
  let laws (p : PositiveDensity) := unframedQuotientLaw C (η p)
  have hCont := (original_annealed_family_continuous_plane SB W₀ S T MI C laws hA).1
  have hPlane (r : ℝ≥0) := original_annealed_family_plane_actualH2 SB W₀ S T MI C laws hA r
  refine ⟨η,fun p => ⟨hIRS p,hA p⟩,?_,hCont,hPlane⟩
  intro p₀ R hR j
  by_cases hj : j = 0
  · subst j
    let (p : PositiveDensity) : IsProbabilityMeasure ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_primitiveConfigurationExact R).aemeasurable).mpr (hProb p)
    have hZero (p : PositiveDensity) : totalVariationDistance
        (expectedFactorialMeasure ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) 0)
        (expectedFactorialMeasure ((η p₀).map (fun Γ => primitiveConfigurationExact Γ R)) 0) = 0 := by
      simp only [expectedFactorialMeasure_zero_of_probability]
      refine le_antisymm (totalVariationDistance_le _ _ _ ?_) (totalVariationDistance_nonneg _ _)
      intro U hU
      rw [sub_self,abs_zero]
    simp only [hZero]
    exact tendsto_const_nhds
  · let : IsProbabilityMeasure (η p₀) := hProb p₀
    let hJ := Nat.pos_of_ne_zero hj
    exact actual_factorial_tv_of_uniform_reference_real η hProb (η p₀) R j
      (fun p => L p.val R hR j hJ) (L p₀.val R hR j hJ)
      (fun p => (hData p).2.2 R hR j hJ)
      ((hData p₀).2.2 R hR j hJ) (hContinuity p₀ R hR j hJ)

end WP.V5.Local.ParameterLaw
