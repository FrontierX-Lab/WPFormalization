import Papers.WP.Proof.Spectral.Huang.ActualDistribution.Compact

/-! Application of the EXACT existing approved generic Cauchy theorem to the
NEW genuinely constructed actual weighted distribution. This does NOT yet
identify its Cauchy transform with a geometric contour or identify eta. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualDistribution
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving MeasureTheory Set TopologicalSpace Filter
open scoped Distributions _root_.Topology

theorem actual_weighted_cauchy_transform_exists {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (E : ActualWeightedExtension G H A b) :
    ∃ (T : ComplexDistribution) (C : ℂ → ℂ),
      (∀ phi : RealTest, T phi = ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      CauchyRepresentation T C ∧
      DifferentiableOn ℂ C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T phi))ᶜ ∧
      (∀ phi : RealTest,
        Tendsto (fun e : ℝ => ∫ x : ℝ, (phi x : ℂ) *
          (C ((x : ℂ)+Complex.I*(e : ℂ))-C ((x : ℂ)-Complex.I*(e : ℂ))))
          (𝓝[>] 0) (𝓝 (-2*(Real.pi : ℂ)*Complex.I*
            ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)))) ∧
      (∀ U : Set ℂ, IsOpen U →
        (∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q U ∧ ∀ z ∈ U, z.im ≠ 0 → Q z=C z) →
        Distribution.IsVanishingOn
          (fun phi : RealTest => ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ))
          {x : ℝ | (x : ℂ) ∈ U}) := by
  obtain ⟨T, hT, hs, hc⟩ := actual_weighted_second_compact_distribution_exists G H A B W D b E
  obtain ⟨C, hrep, han, hjump, hvan⟩ := compact_distribution_cauchy_jump T hc
  refine ⟨T, C, hT, hs, hrep, han, ?_, ?_⟩
  · intro phi
    simpa only [hT] using hjump phi
  · intro U hU hQ phi hphi
    change ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ) = 0
    rw [← hT]
    exact hvan U hU hQ phi hphi

end WP.V5.Spectral.ActualDistribution
