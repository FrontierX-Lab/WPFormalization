import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassConformal
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.Law
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The actual noncompact filled pointed measured space over each original
supported Budd–Curien seed. Family measurability is a separate assertion. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw
open Common VertexRoot GraftRealizationProposal InfiniteGraftBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.ActualFilledNormal
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Exact original effective subgroup of the literal developed graft. -/
abbrev seedNativeGroup (R : SupportedRealizations) (d : SupportedSeed) : SurfaceGroup :=
  actualGraftGroup (R d).atlas (R d).holonomy

/-- The normal coherent lift of this exact original group. -/
def seedNativeLift (R : SupportedRealizations) (d : SupportedSeed) : SL2Lift (Deck (seedNativeGroup R d)) :=
  CoherentLift.classicalLift (Deck (seedNativeGroup R d)) (seedNativeGroup R d).property.2

local instance (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d)) (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)

/-- The original old area's root is kept as its exact old point, after
the cusp filling on its own original group. -/
def seedFilledRoot (R : SupportedRealizations) (d : SupportedSeed) : FilledPoint (seedNativeLift R d).group :=
  oldPoint (seedNativeLift R d).group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection (seedNativeLift R d).group (seedPoint d.val))

def nativeFilledPointed (R : SupportedRealizations) (d : SupportedSeed) : ProperPointedMeasured :=
  groupPointed (seedNativeLift R d).group (seedFilledRoot R d)

/-- The metric probability target uses the genuine analytic filled
structure and its exact old-root mark on this same native seed. -/
def nativeFilledConformalRealization (R : SupportedRealizations) (d : SupportedSeed) :
    ConformalRealization (nativeFilledPointed R d) :=
  groupConformalRealization (seedNativeLift R d).group (seedFilledRoot R d)

/-- The original old root agrees on the native PSL carrier under the
already proved representative-preserving lift identification. -/
theorem native_filled_root_eq_original_old_root (R : SupportedRealizations) (d : SupportedSeed) :
    filledLiftHomeomorph (seedNativeGroup R d) (seedNativeLift R d) (seedFilledRoot R d) =
      nativeOldPoint (seedNativeGroup R d) (seedNativeLift R d)
        (projection (seedNativeGroup R d) (seedPoint d.val)) :=
  filledLift_original_projection _ _ _

/-- The regularization acts on this same old infinite-area seed, and its
new metric space is genuinely noncompact and proper. -/
theorem not_compact_native_seed_filling (R : SupportedRealizations) (d : SupportedSeed) :
    ¬ CompactSpace (nativeFilledPointed R d) := by
  change ¬ CompactSpace (FilledPoint (seedNativeLift R d).group)
  apply not_compact_filled_of_infinite_old_area
  rw [actual_lift_total_area (seedNativeGroup R d) (seedNativeLift R d)]
  exact supportedRealization_area R d

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
