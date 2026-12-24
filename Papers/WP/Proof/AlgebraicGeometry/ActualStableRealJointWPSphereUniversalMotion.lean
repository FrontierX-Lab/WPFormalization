import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalOrigin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiPatchDensity

/-! Lift the motion of the marked points while fixing the ordinary point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
local notation "R₄" => actualWPReference 0 (qₙ + 3) h₄
local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
local notation "M₅" x:max => Surface h₅ x
local notation "Ref" => CompleteSurface (Subtype.val (R₄))
local notation "SL₂" => SL(2, ℝ)

local notation "Γ" r:max => linearGroup (markedImage r)
local notation "Pr" r:max => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ r)
local notation "Target" r:max => CompleteSurface (markedImage r)
local notation "Y₄" x:max => Surface h₄ (R₀ x)

variable (E : CompleteSurface (Subtype.val (actualWPReference 0 (qₙ + 3) (stable_count qₙ)))
    ≃ₜ Surface (stable_count (qₙ + 1)) C) (F : ℍ ≃ₜ ℍ) (b : ℍ)
  (D : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth D.prestable.projection] (J : Surface
    (stable_count (qₙ + 1)) C ≃ₜ Surface (stable_count (qₙ + 1)) D)
local notation "G" => sheet h₅ C E F (UpperHalfPlane.toSL2R b)
local notation "H" L:max => diskMove (UpperHalfPlane.toSL2R b) (diskCenter F L b) F L

theorem based_motion (he : Based C E)
    (hj : ∀ j : Fin (qₙ + 4), J (marked h₅ j) = marked h₅ j ∧
      ∀ᶠ w in 𝓝 (marked h₅ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J w) :
    Based D (E.trans J) := by
  constructor
  · intro j
    rw [Homeomorph.trans_apply, he.1, (hj _).1]
  intro j
  have h := (hj j.succ).2
  rw [← he.1] at h
  filter_upwards [he.2 j, E.continuous.continuousAt.eventually h] with w hw hw'
  exact hw'.comp w hw

theorem lifted_motion (he : Based C E) (he' : Based D (E.trans J))
    (p : ℂ → ℂ) (hj : ∀ z, J (loc h₅ C false z) = loc h₅ D false (z + p z))
    (L : ℍ ≃ₜ ℍ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (((E.trans J) ∘ referenceProjection R₄) ∘ L.symm)) :
    LiftData G p 1 (H L) := by
  let T := diskCenter F L b
  obtain ⟨v, hv⟩ := diskMove_homeo b.toSL2R T F L
  refine ⟨diskMove_zero b.toSL2R T F L b.toSL2R_smul_I (diskCenter_apply F L b),
    ⟨v, fun z => (hv z).symm⟩, _, univ_regular D (E.trans J) L T⁻¹ he'.1 hf, ?_⟩
  intro w _
  change read h₅ D false (J (E (referenceProjection R₄ (L.symm
    (diskLift T⁻¹ (diskRead T (L (F.symm (diskLift b.toSL2R w))))))))) = _
  rw [diskLift_read, L.symm_apply_apply]
  unfold shift sheet
  rw [one_mul]
  conv_lhs => rw [← univ_finite C E he.1, hj, read_loc]

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
