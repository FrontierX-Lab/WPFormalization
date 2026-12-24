import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingLabelled
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMarking

/-! The developed analytic filling has the required direction and every original label. -/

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
open WP.V5.Local.WPSource

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

theorem analytic_filling {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ∞ M] (E : CompleteSurface R.val ≃ₜ M) (F : ℍ ≃ₜ ℍ)
    (he : ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.val.hom a • F z)
    (h : ContractsEnds F (linearGroup R.val))
    (ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm)) :
    ∃ K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₀,
      ∀ i, K (E (referenceCentre P i)) = markedCentre ρ i := by
  obtain ⟨J, hj, hm⟩ := marking_filling ρ F he h
  let T := J.symm.trans E
  let g := (E ∘ referenceProjection R) ∘ F.symm
  have hg (z : ℍ) : T (oldPoint Δ₀ (π₁ z)) = g z := by
    obtain ⟨w, rfl⟩ := F.surjective z
    rw [← hj]
    change E (J.symm (J (referenceProjection R w))) = E (referenceProjection R (F.symm (F w)))
    rw [J.symm_apply_apply, F.symm_apply_apply]
  have ht (p : CompleteSurface G₀) (hp : p ∉ range (markedCentre ρ)) :
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ T p := by
    obtain ⟨x, rfl⟩ := (ordinary_iff ρ).mpr (fun i heq => hp ⟨i, heq.symm⟩)
    exact descend T g ha hg x
  obtain ⟨h₁, h₂⟩ := removable_equivalence T _ (finite_range (markedCentre ρ)) ht
  refine ⟨⟨T.symm.toEquiv, h₂, h₁⟩, ?_⟩
  intro i
  change J (E.symm (E (referenceCentre P i))) = _
  rw [E.symm_apply_apply, hm]

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
