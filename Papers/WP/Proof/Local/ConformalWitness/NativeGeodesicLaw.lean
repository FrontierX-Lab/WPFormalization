import Papers.WP.Proof.Local.ConformalWitness.NativePoincareBorel
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Almost-sure readout for the native subgroup laws defining the complete
local surfaces in Theorem 20.1 and its endpoint in Corollary 20.3. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Stage1.FermiCollar WP.V5.Local.ConformalWitness.AnchoredHull

local notation "SLCover" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "projectSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

variable (lift : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))

local instance (Γ : SurfaceGroup) : DiscreteTopology (lift Γ).group :=
  CoherentLift.lift_discrete (Deck Γ) (lift Γ)

local instance (Γ : SurfaceGroup) : IsCancelSMul (lift Γ).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) (lift Γ)

/-- The finite-density and endpoint conclusions hold almost surely on the
same two native laws where the actual analytic/conformal inputs hold. The
choice of a coherent lift is only used to read the same quotient charts.
The external input is precisely the native Hopf–Tsuji–Sullivan criterion. -/
theorem actual_native_geodesic_dichotomy_ae_of_conformal_inputs
    (η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup) (etaInf : Measure SurfaceGroup)
    (hFinite : ∀ lam, ∀ᵐ Γ ∂η lam,
      ∃ o z : ℍ, projectSL (lift Γ).group z ≠ projectSL (lift Γ).group o ∧
        ∃ L : SLCover (lift Γ).group → ℝ,
          (∀ q ≠ projectSL (lift Γ).group o, 0 ≤ L q) ∧
          (∀ w : ℍ, projectSL (lift Γ).group w ≠ projectSL (lift Γ).group o →
            HarmonicAt (realComplexLift (lift Γ).group L) (w : ℂ)) ∧
          (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (projectSL (lift Γ).group o),
            |L q - actualGreenLogPole (lift Γ).group (projectSL (lift Γ).group o) q| ≤ C))
    (hEndpoint : ∀ᵐ Γ ∂etaInf, Nonempty
      (CuspDiskFamily.FilledPoint (lift Γ).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ))
    (hHTS : ∀ Γ, NativeHopfTsujiSullivanAt Γ UpperHalfPlane.I) :
    (∀ lam, ∀ᵐ Γ ∂η lam, ¬ nativeGeodesicFlowErgodic Γ) ∧
      (∀ᵐ Γ ∂etaInf, nativeGeodesicFlowErgodic Γ) := by
  constructor
  · intro lam
    filter_upwards [hFinite lam] with Γ hΓ
    obtain ⟨o,z,hz,L,hL,hH,hNorm⟩ := hΓ
    have hsSL := actual_poincare_summable_of_normalized_green (lift Γ).group o z hz L hL hH hNorm
    have hs := (actual_native_poincare_summable_iff_lift Γ (lift Γ) z).mpr hsSL
    have hsI := (native_poincare_summable_basepoint_iff Γ z UpperHalfPlane.I).mp hs
    exact fun hErgodic => (hHTS Γ).mp hErgodic hsI
  · filter_upwards [hEndpoint] with Γ hPlane
    exact actual_native_geodesic_ergodic_of_filled_plane Γ (lift Γ) UpperHalfPlane.I hPlane (hHTS Γ)

end WP.V5.Local.ConformalWitness
