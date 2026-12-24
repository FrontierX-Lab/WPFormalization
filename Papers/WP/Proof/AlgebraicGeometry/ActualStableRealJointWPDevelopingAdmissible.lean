import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingEnds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingNative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiscrete
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingReference

/-! All original geometric marking and finite-area conditions for a developed representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.RawFibre.Cusps WP.V5.Stage1.CyclicUnfold

local notation "Ω₀" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "μ₀" => WP.Geometry.HyperbolicModel.OrbitSurface.area

open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.FilledComplex

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

theorem reference_analytic (R : CofiniteSurfaceGroup) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (referenceProjection R) :=
  ((oldPoint_analytic (linearGroup R.val)).comp
    (WP.Geometry.HyperbolicModel.OrbitSurface.analytic_projection (linearGroup R.val))).of_le
      (by simp)

theorem marked_ends (F : ℍ ≃ₜ ℍ)
    (h : ∀ i, ∃ U ∈ 𝓝 (referenceCentre P i),
      ∀ z : ℍ, referenceProjection R z ∈ U → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z) :
    ContractsEnds F Δ₀ := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  apply analytic_contracts
  intro c
  obtain ⟨i, rfl⟩ := (peripheralCuspClassEquiv R.val L₀ P).surjective c
  exact h i

theorem admissible (ρ : FN.Representation R) (F : ℍ ≃ₜ ℍ)
    (he : ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.hom a • F z)
    (ho : IsotopicToIdentity F) (h : ContractsEnds F Δ₀) : FN.Admissible P ρ := by
  let S := representationImage R ρ (discrete ρ F he) (torsionFree ρ F he)
  let e : Deck R.val ≃* Deck S :=
    MulEquiv.ofBijective ρ.hom.rangeRestrict
      ⟨fun _ _ ha => faithful ρ F he (congrArg Subtype.val ha), ρ.hom.rangeRestrict_surjective⟩
  obtain ⟨hf, ht⟩ := native_peripheral R S F e he h
  exact ⟨faithful ρ F he, discrete ρ F he, torsionFree ρ F he, hf, ht, F, ho, he⟩

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
