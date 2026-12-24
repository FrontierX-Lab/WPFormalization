import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusLift
import Papers.WP.Proof.Topology.PlanarJordanBridge

/-! Lifting an arbitrarily reparametrized circle without changing its traversal bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open scoped unitInterval
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

open WP.Topology.PlanarJordanBridge
local notation "S₁" => Metric.sphere (0 : ℂ) 1

theorem annulus_phase (e : S₁ ≃ₜ S₁) :
    ∃ θ : C(I, ℝ), (∀ t, Circle.exp (θ t) = e (circleParam t)) ∧
      |θ 1 - θ 0| ≤ 2 * π := by
  let c : C(I, Circle) := ⟨fun t => e (circleParam t),
    e.continuous.comp (continuous_circleParam.comp continuous_subtype_val)⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective (c 0)
  obtain ⟨θ, hθ, _⟩ := Circle.isCoveringMap_exp.exists_path_lifts c s hs.symm
  have he (t : I) : Circle.exp (θ t) = e (circleParam t) := congrFun hθ t
  have hu (t : I) (ht : Circle.exp (θ t) = Circle.exp (θ 0)) : t = 0 ∨ t = 1 := by
    by_cases hn : (t : ℝ) = 1
    · exact Or.inr (Subtype.ext hn)
    left
    rw [he, he] at ht
    exact Subtype.ext (circleParam_injOn ⟨t.property.1, lt_of_le_of_ne t.property.2 hn⟩
      ⟨le_rfl, zero_lt_one⟩ (e.injective ht))
  refine ⟨θ, he, abs_le.mpr ⟨?_, ?_⟩⟩
  · by_contra! hb
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 θ.continuous
      (show θ 0 - 2 * π ∈ Icc (θ 1) (θ 0) from
        ⟨by linarith, by linarith [Real.pi_pos]⟩)
    have h := hu t (by rw [ht]; exact Circle.periodic_exp.sub_eq _)
    rcases h with rfl | rfl <;> linarith [Real.pi_pos]
  by_contra! hb
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 θ.continuous
    (show θ 0 + 2 * π ∈ Icc (θ 0) (θ 1) from
      ⟨by linarith [Real.pi_pos], by linarith⟩)
  have h := hu t (by rw [ht]; exact Circle.periodic_exp _)
  rcases h with rfl | rfl <;> linarith [Real.pi_pos]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
