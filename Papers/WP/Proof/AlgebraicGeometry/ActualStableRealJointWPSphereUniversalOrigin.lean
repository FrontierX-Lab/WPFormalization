import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalProject

/-! Lift the additional mark to the origin of a fixed reference disk. -/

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

theorem based_origin (E : Ref ≃ₜ M₅ C) (hE : Based C E) :
    ∃ (F : ℍ ≃ₜ ℍ) (b : ℍ),
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R₄) ∘ F.symm) ∧
      sheet h₅ C E F b.toSL2R 0 = 0 := by
  obtain ⟨F, r, K, hf, hk, hp⟩ := based_project C E hE
  let p := forgetPoint C (marked h₅ 0)
  have ho : Ordinary _ (K p) := by
    apply (ordinary_iff r).mpr
    intro j he
    rw [← hk] at he
    exact free_position h₄ (F := C) j (congrArg Surface.point (K.injective he))
  obtain ⟨q, hq⟩ := ho
  obtain ⟨b, rfl⟩ := OrbitSurface.projection_surjective (Γ r) q
  have hz : E (referenceProjection R₄ (F.symm b)) = marked h₅ 0 := by
    have h := hp (F.symm b)
    rw [F.apply_symm_apply, hq] at h
    exact (unlabel C).injective (K.injective h)
  refine ⟨F, b, hf, ?_⟩
  rw [centered_zero h₅ C E F b.toSL2R b b.toSL2R_smul_I, hz]
  rw [show (0 : Fin (qₙ + 4)) = three (stable_count (qₙ + 1)) 0 from rfl, ← loc_zero, read_loc]

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
