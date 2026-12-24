import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyPoint

/-! Every based disk solution gives C¹ word lifts in the very same gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


open Beltrami BorderedWP

variable (b : ℍ) (F : ℍ ≃ₜ ℍ) (L : E → ℍ ≃ₜ ℍ)
    {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n}
    {ℓ₀ : Fin n → ℝ}


local notation "H" => centredDisk b F L

theorem calibrated_regular {r₀ : MarkedRepresentation P ℓ₀} {f : E → MarkedRepresentation P ℓ₀}
    (hF : ∀ (c : Deck G.val) z, F ((c : PSL2) • z) = r₀.val.hom c • F z)
    (hL : ∀ᶠ y in 𝓝 x, ∀ (c : Deck G.val) z, L y ((c : PSL2) • z) = (f y).val.hom c • L y z)
    {μ : E → Coeff} {d : ℝ} (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hd : 0 < d)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) d → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) d)
    (ho : ∀ (a : Deck G.val) (A : SL₂), a ≠ 1 → proj A = r₀.val.hom a →
      ∀ᶠ v in 𝓝 (x, diskOrbit b.toSL2R A b 1), DifferentiableAt ℂ (H v.1) v.2) :
    Holonomy.Regular (calibrated b F L f) x := by
  apply regular_of_orbit
  intro a ha
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r₀.val.hom a)
  change proj A = r₀.val.hom a at hA
  have he := (hL.and h).mono fun y hy =>
    calibrated_orbit b F L f hA hF y hy.1 hy.2
  refine ⟨(phase_sample hμ h₀ hd hs h (diskOrbit_mem b.toSL2R A b 1)
    (ho a A ha hA)).congr_of_eventuallyEq he, ?_⟩
  rw [he.self_of_nhds]
  have hu := phase_unit h.self_of_nhds
  refine mul_ne_zero (norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)) ?_
  have hh := (diskMove_orbit_ne b.toSL2R (diskCenter F (L x) b) F (L x) b hF ha hA).1
  have hz : diskOrbit b.toSL2R A b 0 = 0 := by
    rw [diskOrbit, show (0 : Fin 4).val = 0 from rfl, pow_zero, one_smul,
      inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I b).symm]
    simp [cayley]
  change H x (diskOrbit b.toSL2R A b 1) ≠ H x (diskOrbit b.toSL2R A b 0) at hh
  rwa [hz, h.self_of_nhds.2.1] at hh

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
