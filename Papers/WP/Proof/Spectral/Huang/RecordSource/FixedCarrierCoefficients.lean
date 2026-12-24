import Papers.WP.Proof.Spectral.Huang.RecordSource.CarrierCutoffIndependence
import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.KernelCoefficientConsistency

noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.CriticalCountProof
  Finset MeasureTheory

/-- True R-independence of the finite integral, including nonpositive edge
vectors where the literal intrinsic fibre vanishes. -/
theorem carrier_coefficient_order_independent {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(n R S j:ℕ)(f:ℝ→ℝ)(T:ℝ)
    (hj:1≤j)(hjR:j≤R)(hjS:j≤S) :
    actualCarrierCoefficient G A h a k hs n R j f T=actualCarrierCoefficient G A h a k hs n S j f T := by
  have hst : 3≤2*h+a+k := by unfold Stable at hs;omega
  unfold actualCarrierCoefficient
  congr 1
  apply sum_congr rfl
  intro p _hp
  unfold actualPatternCoefficient
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp only
    by_cases hy : ∀e,0<y e
    · have hx : ∀i,0≤p.slotLengths y i := fun i=>(p.slotLengths_positive y hy i).le
      rw [retained_kernel_coefficient_eq_canonical G p n h a R j hst hj hjR _ hx,
        retained_kernel_coefficient_eq_canonical G p n h a S j hst hj hjS _ hx]
    · rw [edge_fibre_zero_nonpositive A h a k hs p f T y hy]
      simp only [zero_mul]

/-- Literal finite sum at order j and a cutoff chosen from the admissible
TEST itself. No asymptotic theorem, selected orbital kappa or limit conclusion
occurs in this definition; the following theorem proves its canonical scope. -/
def fixedCarrierCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(n j:ℕ)(f:HuangTestSpace) : ℝ :=
  actualCarrierCoefficient G A h a k hs n j j f (testCutoff f)

/-- The exact same coefficient for EVERY valid R,T; independence is proved,
not stored as a consistency field. -/
theorem carrier_coefficient_eq_fixed {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(n R j:ℕ)(f:HuangTestSpace)(T B:ℝ)
    (hf:HuangTest f T B)(hj:1≤j)(hjR:j≤R) :
    actualCarrierCoefficient G A h a k hs n R j f T=fixedCarrierCoefficient G A h a k hs n j f := by
  rw [carrier_coefficient_cutoff_independent G A h a k hs n R j f T (testCutoff f)
    hf.2.2.2.2.2 (test_valid f).2.2.2.2.2]
  exact carrier_coefficient_order_independent G A h a k hs n R j j f (testCutoff f) hj hjR le_rfl
end WP.V5.Spectral.RecordsProof
