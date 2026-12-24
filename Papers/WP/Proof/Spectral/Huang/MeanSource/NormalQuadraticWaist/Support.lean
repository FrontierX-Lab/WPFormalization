import Papers.WP.Proof.External.Classical.HuangActualBorderedIntrinsicFibre
import Papers.WP.Proof.Spectral.Huang.RecordSource.CarrierCoefficientVanishing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof MeasureTheory Finset
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- Literal finite carrier coefficients vanish above the physical filling
support, using precisely the normal same-source intrinsic input. -/
theorem carrier_coefficient_above_support {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (h a k : ℕ) (hs : Stable h (a+k)) (n R j : ℕ) (f : ℝ→ℝ) (T B : ℝ)
    (hk : 1 ≤ k) (hf : HuangTest f T B)
    (hm : 2*T/Real.pi < (carrierComplexity h a k : ℝ)) :
    actualCarrierCoefficient G A h a k hs n R j f T=0 := by
  obtain ⟨K,_hK,hclassic⟩ := Classical.actual_normal_bordered_intrinsic_fibre G H A Bsrc Wsrc Dsrc
  have hz (p : CarrierPattern k) (y : p.Edge→ℝ) : edgeFibre A h a k hs p f T y=0 := by
    by_cases hy : ∀ e,0<y e
    · change huangCarrierFibre G A.bordered h a k hs (p.slotLengths y) f T=0
      exact (hclassic h a k hs hk (p.slotLengths y) (p.slotLengths_positive y hy) f T B hf).2.2 hm
    · exact edge_fibre_zero_nonpositive A h a k hs p f T y hy
  unfold actualCarrierCoefficient
  have hp (p : CarrierPattern k) : actualPatternCoefficient G A h a k hs p n R j f T=0 := by
    unfold actualPatternCoefficient
    simp only [hz,zero_mul,integral_zero]
  simp only [hp,sum_const_zero,mul_zero]

end WP.V5.Spectral.NormalQuadraticWaist
