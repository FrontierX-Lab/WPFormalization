import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspFrame

/-! Logarithmic coordinates with the actual marked generator as positive period. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ


open Set Metric Developing
namespace CuspLoop


open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.WPSource WP.V5.GenuineChildCut


variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "Δ₀" => linearGroup (markedImage ρ)
local notation "π₂" => OrbitSurface.projection (Δ₀)

theorem marked_period (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hp : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) (i : Fin n)
    {f : ℂ → CompleteSurface (markedImage ρ)} (hf : Immerses (Δ₀) f 0)
    (he : f 0 = markedCentre ρ i) :
    ∃ (Q : ℂ → ℂ) (L : ℝ) (T : SL₂), CuspCoordinate Q 0 ∧ 0 < L ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ v : ℍ, qParam L v = Q w →
        f w = oldPoint (Δ₀) (π₂ (T • v))) ∧
      ∀ v : ℍ, T • (L +ᵥ v) = ρ.val.hom (P.generator i) • T • v := by
  let c := ends ρ i
  obtain ⟨Q,hQ,h⟩ := centre_logarithms (Δ₀) hf c he
  have ho := positive_orientation ρ F hp i
  rw [← word_deck] at ho
  obtain ⟨T,hT,ht⟩ := positive_period (Δ₀) (word ρ i) c rfl ho
  refine ⟨Q,|cuspClassShift (Δ₀) c|,T,hQ,abs_pos.mpr (cuspClassShift_ne_zero _ c),?_,?_⟩
  · filter_upwards [h] with w hw v hv
    rw [hT]
    exact hw.2 v hv
  intro v
  rw [← word_deck]
  exact (ht v).trans (mk_smul _ _).symm

end CuspLoop
end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
