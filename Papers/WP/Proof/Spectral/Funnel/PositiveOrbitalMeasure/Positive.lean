import Papers.WP.Proof.Spectral.Funnel.PositiveOrbitalMeasure.Functional
import Mathlib.Algebra.Order.Module.PositiveLinearMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.PositiveOrbital
open WP WP.External WP.V5.Spectral WP.V5.Spectral.OrientedFunnel
open WP.V5.Spectral.NativeFullAssembly WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.ActualOrientedPrimitive
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open MeasureTheory Set Real
open scoped CompactlySupported UpperHalfPlane

lemma physical_oriented_nonneg (phi : ℝ→ℝ) (hphi : ∀x,0≤phi x) (s : ℝ) :
    0≤physicalOrientedOrbital phi s := by
  unfold physicalOrientedOrbital
  split_ifs with hs
  · let := actual_funnel_free ⟨s,hs⟩
    dsimp only
    apply tsum_nonneg
    intro a
    apply tsum_nonneg
    intro n
    have hlen := length_pos (actualFunnelGroup ⟨s,hs⟩) a
    apply div_nonneg
    · exact mul_nonneg hlen.le (hphi _)
    · apply mul_nonneg (by norm_num)
      apply Real.sinh_nonneg_iff.mpr
      positivity
  · exact le_rfl

/-- Positivity comes from actual positive lengths and the ORIGINAL orbital
coefficients, before invoking any representation theorem. -/
lemma orbital_pairing_nonneg (phi : C_c(ℝ,ℝ)) (hphi : 0≤phi) : 0≤orbitalPairing phi := by
  unfold orbitalPairing
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0<s at hs
  apply mul_nonneg
  · apply div_nonneg
    · exact Real.sinh_nonneg_iff.mpr (by positivity)
    · positivity
  · apply physical_oriented_nonneg
    intro x
    exact hphi (|x|)

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (BG : ∀s:Waist,CoreGeodesicBackground s)
  (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
include G H A Bsrc Wsrc Dsrc BG J PC

/-- INTERNAL actual positive-functional construction. Its data is exactly
the raw geometric pairing; all linearity/positivity proofs are supplied by
OWN theorems, rather than result fields in a paper-specific interface. Public
representation statements below will use raw orbitalPairing, not this
proof-carrying constructor in their TYPE. -/
def orbitalPositiveLinearMap : C_c(ℝ,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun phi=>orbitalPairing phi
      map_add' := orbital_pairing_add G H A Bsrc Wsrc Dsrc BG J PC
      map_smul' := by
        intro c phi
        change orbitalPairing (c • (phi:ℝ→ℝ))=c*orbitalPairing (phi:ℝ→ℝ)
        exact orbital_pairing_smul G H A Bsrc Wsrc Dsrc c phi }
    (fun phi hphi=>orbital_pairing_nonneg phi hphi)
end WP.V5.Spectral.PositiveOrbital
