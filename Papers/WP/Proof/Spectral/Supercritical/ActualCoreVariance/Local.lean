import Papers.WP.Proof.Geometry.ActualTrimmedPoincare.ActualAmbientTrimmedRestriction
import Papers.WP.Proof.Spectral.Supercritical.ActualNativeCoreTrace.Mean

/-! SAME actual smooth ambient function: actual caller extension/Poincare,
then the genuine masked-area inclusion transports its centered variance. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.ActualCoreVariance
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.ActualNativeCoreTrace
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z∈cutOpen Gamma F) (hf : OrbitSurface.area Gamma univ≠⊤)

include hs hd hf

/-- Normal ORIGINAL geodesic Neumann gamma-gap yields the actual old masked
centered variance. No variance domination or C_B operator is an input. -/
theorem actual_original_masked_variance_bound
    (b : ℝ) (hb : ∀c∈F,Classes.length Gamma c<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (gamma : ℝ) (hgamma : 0<gamma)
    (hgap : originalNeumannVarianceGap (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) gamma)
    (u : OrbitSurface Gamma→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u)<⊤) :
    let mu:=(canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)).restrict
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b)
    (∫⁻q,ENNReal.ofReal (‖u (closedPieceAmbientMap Gamma F z q)-
      (⨍y,u (closedPieceAmbientMap Gamma F z y)∂mu)‖^2)∂mu)≤
      ENNReal.ofReal (4/gamma)*domainGradientEnergy (pieceGroup Gamma F z)
        (actualTrimmedPieceDomain Gamma F z b)
        (fun t=>fderiv ℝ (planeLift Gamma u) t (1,0))
        (fun t=>fderiv ℝ (planeLift Gamma u) t (0,1)) := by
  dsimp only
  let U:=u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b
  obtain ⟨hU,hweak⟩:=actual_ambient_trimmed_L2_weak_restriction Gamma F hs hd z hz b hb hsmall u hu
  have hfinite:domainGradientEnergy (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
      (fun t=>fderiv ℝ (planeLift Gamma u) t (1,0))
      (fun t=>fderiv ℝ (planeLift Gamma u) t (0,1))<⊤ :=
    (actual_ambient_trimmed_gradient_energy_le_closed Gamma F z hz b hG u hu).trans_lt hE
  have hpoin:=actual_trimmed_poincare_from_original_gap Gamma hf F hs hd z hz b hb hsmall
    gamma hgamma hgap U hU _ _ hweak hfinite
  have hmean:=trimmed_average_eq_original_mask Gamma F z b (u ∘ closedPieceAmbientMap Gamma F z)
  change (⨍y,U y∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b))=_ at hmean
  unfold quotientCenteredSquareMass at hpoin
  rw [hmean] at hpoin
  have hemb : MeasurableEmbedding (actualTrimmedPieceInclusion Gamma F z b) := by
    apply (actualTrimmedPieceInclusion_isEmbedding Gamma F z b).measurableEmbedding
    rw [actualTrimmedPieceInclusion_range]
    exact (actualTrimmedAmbient_measurable Gamma F b).preimage
      (closedPieceAmbientMap_continuous Gamma F z).measurable
  rw [←(actual_trimmed_piece_measurePreserving Gamma F z b).lintegral_comp_emb hemb]
  exact hpoin

end WP.V5.Stage1.ActualCoreVariance
