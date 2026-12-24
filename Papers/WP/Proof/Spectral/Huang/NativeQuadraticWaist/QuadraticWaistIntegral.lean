import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.SingletonEdgeCoordinates
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativeTwoCuspFilling
import Papers.WP.Proof.Spectral.Huang.QuadraticCarrier.QuadraticCarrierCoefficient

noncomputable section
universe u v w
namespace WP.V5.Spectral.NativeQuadraticWaistProof
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.QuadraticCarrierProof MeasureTheory Set Real

/-- The exact one-dimensional native nonsimple waist integral. Coordinate
measure and intrinsic carrier volume normalizations are proved, not fields.
This does NOT identify the native filling model with the concrete F_s. -/
theorem quadratic_native_waist_base {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (hs:Stable 0 (2+1))(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A 0 2 1 hs 2 1 1 f T=
      ∫s in Ioi (0:ℝ),(sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A hs f T s := by
  rw [quadratic_carrier_single_pattern]
  unfold actualPatternCoefficient
  rw [singleton_edge_integral singletonPattern]
  change (∫s:ℝ,edgeFibre A 0 2 1 hs singletonPattern f T (fun _=>s)*
    retainedKernelCoefficient G singletonPattern 2 0 2 1 1 (fun _:Fin 1=>s))=_
  rw [←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs0:0 < s
  · rw [indicator_of_mem (show s∈Ioi (0:ℝ) from hs0)]
    rw [quadratic_retained_kernel G singletonPattern 2 1 le_rfl (fun _:Fin 1=>s) hs0]
    have hL:∀i:Fin 3,0 ≤ carrierBoundaryLengths 2 (fun _:Fin 1=>s) i := by
      intro i
      refine Fin.addCases (m:=2) (n:=1) ?_ ?_ i
      · intro j
        simpa only [carrierBoundaryLengths,Fin.append_left] using (show (0:ℝ) ≤ 0 from le_rfl)
      · intro j
        simpa only [carrierBoundaryLengths,Fin.append_right] using hs0.le
    rw [actual_pants_volume G _ hL]
    norm_num only [Nat.choose_self,Nat.cast_one,one_mul]
    change nativeTwoCuspFilling G A hs f T s*(sinh (s/2)/(4*Real.pi^2))=
      (sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A hs f T s
    ring
  · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from hs0)]
    have hy:¬∀e:singletonPattern.Edge,0 < (fun _=>s) e := by
      intro hy
      exact hs0 (hy (singletonPattern.edgeOfSlot 0))
    rw [edge_fibre_zero_nonpositive A 0 2 1 hs singletonPattern f T (fun _=>s) hy,zero_mul]

/-- Every ambient cusp count and record cutoff uses precisely this same
native waist functional, with the source binomial coefficient. -/
theorem quadratic_native_waist_all_cusps {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (hs:Stable 0 (2+1))(n R:ℕ)(hR:1 ≤ R)(f:ℝ→ℝ)(T:ℝ) :
    actualCarrierCoefficient G A 0 2 1 hs n R 1 f T=
      (Nat.choose n 2:ℝ)*
        ∫s in Ioi (0:ℝ),(sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A hs f T s := by
  rw [quadratic_carrier_coefficient_polynomial G A hs n R hR f T,
    quadratic_native_waist_base G A hs f T]

end WP.V5.Spectral.NativeQuadraticWaistProof
