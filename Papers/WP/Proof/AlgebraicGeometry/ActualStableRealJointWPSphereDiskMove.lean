import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftData

/-! The marked developing homeomorphisms lift exactly the fixed affine motion. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
variable {n : ℕ} (hr : 2 < 2 * 0 + n) {R : CofiniteSurfaceGroup}
  (P : PeripheralSystem R.val n)
  (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
  (E : CompleteSurface R.val ≃ₜ Surface hr C) (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

variable (D : StableMarkedCurveFamily G₀ 0 n) [Smooth D.prestable.projection]
  (J : Surface hr C ≃ₜ Surface hr D) (F' : ℍ ≃ₜ ℍ)

theorem moves_sheet (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    (φ : ℂ → ℂ) (t : ℂ)
    (hJ : ∀ w, J (loc hr C false w) = loc hr D false (w + t * φ w))
    (T : SL(2, ℝ)) (w : ℂ) :
    sheet hr D (E.trans J) F' T⁻¹ (diskMove S T F F' w) =
      shift (sheet hr C E F S) φ t w := by
  change read hr D false (J (E (referenceProjection R (F'.symm
    (diskLift T⁻¹ (diskRead T (F' (F.symm (diskLift S w))))))))) = _
  rw [diskLift_read, F'.symm_apply_apply]
  unfold shift sheet
  conv_lhs => rw [← finite_sheet hr P C E hE, hJ, read_loc]

theorem lifts_motion (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    (φ : ℂ → ℂ) (t : ℂ)
    (hJ : ∀ w, J (loc hr C false w) = loc hr D false (w + t * φ w))
    (hj : ∀ j, J (marked hr j) = marked hr j)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (((E.trans J) ∘ referenceProjection R) ∘ F'.symm))
    (b : ℍ) (hS : S • UpperHalfPlane.I = b) :
    LiftData (sheet hr C E F S) φ t (diskMove S (diskCenter F F' b) F F') := by
  let T := diskCenter F F' b
  obtain ⟨u, hu⟩ := diskMove_homeo S T F F'
  have he (j) : (E.trans J) (referenceCentre P j) = marked hr j := by
    rw [Homeomorph.trans_apply, hE, hj]
  exact ⟨diskMove_zero S T F F' hS (diskCenter_apply F F' b), ⟨u, fun w => (hu w).symm⟩,
    _, sheet_regular hr P D (E.trans J) F' T⁻¹ he hf,
    fun w _ => moves_sheet hr P C E F S D J F' hE φ t hJ T w⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
