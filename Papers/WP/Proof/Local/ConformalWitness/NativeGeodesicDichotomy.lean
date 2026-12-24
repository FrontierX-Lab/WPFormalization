import Papers.WP.Proof.Local.ConformalWitness.NativeGeodesicFlow
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenOrbitalIdentity

/-! The pointwise reduction in Corollary 20.3 on the actual native flow.
The classical Hopf–Tsuji–Sullivan implication remains an explicit input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff Topology

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.FermiCollar WP.V5.Local.ConformalWitness.AnchoredHull

local notation "SLCover" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "projectSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

/-- The independently classical Hopf–Tsuji–Sullivan equivalence for the
literal original geodesic flow and the effective deck action. The source
is Sullivan [177] and Basmajian–Hakobyan–Šarić [19], §1.1, conditions (2)–(3).
This definition serves as the named explicit classical premise. -/
def NativeHopfTsujiSullivanAt (Γ : SurfaceGroup) (z : ℍ) : Prop :=
  nativeGeodesicFlowErgodic Γ ↔
    ¬ Summable (fun γ : Deck Γ => Real.exp (-dist z ((γ : PSL2) • z)))

/-- The pointwise finite-density implication uses the same normalized
original kernel that the Appendix X exhaustion constructs. -/
theorem actual_native_geodesic_not_ergodic_of_normalized_green
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (o z : ℍ) (hz : projectSL l.group z ≠ projectSL l.group o)
    (L : SLCover l.group → ℝ)
    (hL : ∀ q ≠ projectSL l.group o, 0 ≤ L q)
    (hH : ∀ w : ℍ, projectSL l.group w ≠ projectSL l.group o →
      HarmonicAt (realComplexLift l.group L) (w : ℂ))
    (hNorm : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] (projectSL l.group o),
      |L q - actualGreenLogPole l.group (projectSL l.group o) q| ≤ C)
    (hHTS : NativeHopfTsujiSullivanAt Γ z) :
    ¬ nativeGeodesicFlowErgodic Γ := by
  intro hErgodic
  have hs := actual_poincare_summable_of_normalized_green l.group o z hz L hL hH hNorm
  exact hHTS.mp hErgodic ((actual_native_poincare_summable_iff_lift Γ l z).mpr hs)

/-- The pointwise endpoint implication in Corollary 20.3. The supplied
conformal plane is the same actual filled surface from Appendix N. -/
theorem actual_native_geodesic_ergodic_of_filled_plane
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (z : ℍ) (hPlane : Nonempty (CuspDiskFamily.FilledPoint l.group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ))
    (hHTS : NativeHopfTsujiSullivanAt Γ z) :
    nativeGeodesicFlowErgodic Γ := by
  exact hHTS.mpr (actual_native_poincare_diverges_of_filled_plane Γ l z hPlane)

end WP.V5.Local.ConformalWitness
