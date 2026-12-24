import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.PartialLaplacian

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LocalTrialTransport
open Set MeasureTheory
open scoped UpperHalfPlane

/-- Compact chart integrals use the actual hyperbolic area upstairs. Joint
continuity gives domination on compact parameter sets, with no norm/error
estimate supplied as a field. -/
theorem compact_hyperbolic_integral_continuous {J : Set ℝ} {K : Set ℍ}
    (hJ : IsCompact J) (hK : IsCompact K) {G : ℝ → ℍ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (J ×ˢ K)) :
    ContinuousOn (fun s => ∫ z in K, G s z) J := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := Measure.comap Subtype.val volume
  have : IsFiniteMeasureOnCompacts μK :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  have hh : Continuous (fun p : J × K => G p.1.val p.2.val) :=
    hG.comp_continuous
      (show Continuous (fun p : J × K => (p.1.val,p.2.val)) by fun_prop)
      (fun p : J × K => ⟨p.1.property,p.2.property⟩)
  have hi : Continuous (fun s : J => ∫ z : K, G s.val z.val ∂μK) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μK)
        (f := fun (s : J) (z : K) => G s.val z.val) hh isCompact_univ)
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hi using 1
  funext s
  exact (integral_subtype_comap hK.isClosed.measurableSet (G s.val)).symm

/-- The squared residual of a real smooth local family has a continuous
integral on any fixed compact actual hyperbolic chart. This does not assert
that the smooth family exists for the paper's full model family. -/
theorem compact_residual_mass_continuous {J : Set ℝ} {K : Set ℍ}
    {Ω : Set (ℝ × ℂ)} {F : ℝ × ℂ → ℂ} {β : ℝ → ℝ}
    (hJ : IsCompact J) (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω)
    (hβ : ContinuousOn (fun p : ℝ × ℂ => β p.1) Ω)
    (hJK : ∀ s ∈ J, ∀ z ∈ K, (s,(z:ℂ)) ∈ Ω) :
    ContinuousOn (fun s => ∫ z in K,
      ‖-((z.im^2 : ℝ):ℂ) * Laplacian.laplacian (fun w => F (s,w)) (z:ℂ)
        - (β s:ℂ)*F (s,(z:ℂ))‖^2) J := by
  apply compact_hyperbolic_integral_continuous hJ hK
  have hc := (hyperbolic_residual_continuous hΩ hF hβ).comp
    (show ContinuousOn (fun p : ℝ × ℍ => (p.1,(p.2:ℂ))) (J ×ˢ K) from
      (by fun_prop : Continuous (fun p : ℝ × ℍ => (p.1,(p.2:ℂ)))).continuousOn)
    (fun p hp => hJK p.1 hp.1 p.2 hp.2)
  exact hc.norm.pow 2

/-- The same genuinely derived continuity applies to physical norm mass. -/
theorem compact_norm_mass_continuous {J : Set ℝ} {K : Set ℍ}
    {Ω : Set (ℝ × ℂ)} {F : ℝ × ℂ → ℂ}
    (hJ : IsCompact J) (hK : IsCompact K)
    (hF : ContinuousOn F Ω)
    (hJK : ∀ s ∈ J, ∀ z ∈ K, (s,(z:ℂ)) ∈ Ω) :
    ContinuousOn (fun s => ∫ z in K, ‖F (s,(z:ℂ))‖^2) J := by
  apply compact_hyperbolic_integral_continuous hJ hK
  exact (hF.comp
    (show ContinuousOn (fun p : ℝ × ℍ => (p.1,(p.2:ℂ))) (J ×ˢ K) from
      (by fun_prop : Continuous (fun p : ℝ × ℍ => (p.1,(p.2:ℂ)))).continuousOn)
    (fun p hp => hJK p.1 hp.1 p.2 hp.2)).norm.pow 2

end WP.V5.Stage1.LocalTrialTransport
