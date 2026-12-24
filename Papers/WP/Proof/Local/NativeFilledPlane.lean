import Papers.WP.Proof.Local.DiscCapacityObstruction
import Papers.WP.Proof.Local.FilledCoverNative
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledTransientEvent

/-! On the original filled supported lift, the conformal plane follows
from metric cover estimates and simply connected uniformization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot InfiniteAreaClassLaw WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness WP.V5.Stage1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Local.ConformalWitness.CuspDiskFamily

local instance capacityLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance capacityLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)

theorem native_filled_plane_of_covers (R : SupportedRealizations) (d : SupportedSeed)
    (δ : ℝ) (hδ : 0 < δ)
    (h : HasArbitrarilySmallCovers δ (toProperGHP (nativeFilledPointed R d))) :
    Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) := by
  let _ : SimplyConnectedSpace (FilledPoint (seedNativeLift R d).group) :=
    native_filled_simplyConnected R d
  let _ : NoncompactSpace (FilledPoint (seedNativeLift R d).group) :=
    ⟨fun h => not_compact_native_seed_filling R d ⟨h⟩⟩
  let _ : SecondCountableTopology (FilledPoint (seedNativeLift R d).group) :=
    filled_secondCountable (seedNativeLift R d).group
  obtain hp | hd := simply_connected_uniformization (FilledPoint (seedNativeLift R d).group)
  · exact hp
  · exact (DiscMetric.no_disc_of_small_covers (nativeFilledPointed R d)
      (nativeFilledConformalRealization R d) δ hδ h hd).elim

end WP.V5.Brownian.BC.WPQStarClassCoupling
