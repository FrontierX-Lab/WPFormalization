import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

noncomputable section
universe u v w
namespace WP.V5.Spectral.NativeQuadraticWaistProof
open WP WP.External WP.V5.Spectral MeasureTheory

/-- The original native intrinsic filling fibre at the actual physical waist.
This is a defined integral from G,A, not a free function or model identity. -/
def nativeTwoCuspFilling {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (hs:Stable 0 (2+1))(f:ℝ→ℝ)(T s:ℝ) : ℝ :=
  huangCarrierFibre G A.bordered 0 2 1 hs (fun _:Fin 1=>s) f T

/-- At positive physical s, the normalized native fibre is exactly the raw
intrinsic WP integral because the SAME actual V0,3 equals1. -/
theorem native_filling_eq_raw {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (hs:Stable 0 (2+1))(f:ℝ→ℝ)(T s:ℝ)(hs0:0 < s) :
    nativeTwoCuspFilling G A hs f T s=
      ∫X,huangFillingOrbital
        (A.bordered.realize 0 2 1 hs (fun _:Fin 1=>s) (fun _=>hs0) X) f T
        ∂G.wpMeasure 0 (2+1) (carrierBoundaryLengths 2 (fun _:Fin 1=>s)) := by
  have hx:∀i:Fin 1,0 < (fun _:Fin 1=>s) i := fun _=>hs0
  have hL:∀i:Fin 3,0 ≤ carrierBoundaryLengths 2 (fun _:Fin 1=>s) i := by
    intro i
    refine Fin.addCases (m:=2) (n:=1) ?_ ?_ i
    · intro j
      simpa only [carrierBoundaryLengths,Fin.append_left] using (show (0:ℝ) ≤ 0 from le_rfl)
    · intro j
      simpa only [carrierBoundaryLengths,Fin.append_right] using hs0.le
  change huangCarrierFibre G A.bordered 0 2 1 hs (fun _:Fin 1=>s) f T=_
  unfold huangCarrierFibre
  rw [dite_eq_left hx,actual_pants_volume G _ hL,div_one]

/-- Existing actual fibre measurability transports to the physical waist. -/
theorem native_filling_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (hs:Stable 0 (2+1))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    Measurable (nativeTwoCuspFilling G A hs f T) :=
  (A.fibre_measurable 0 2 1 hs f T B hf).comp (by fun_prop)

end WP.V5.Spectral.NativeQuadraticWaistProof
