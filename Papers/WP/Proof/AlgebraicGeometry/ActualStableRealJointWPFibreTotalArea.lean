import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreWeightExpression

/-! The area of a smooth algebraic fibre is half the area of its uniformizing orbit surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

open Metric
local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection] (S : Forget.Fibre.System (Drop.forget hr) C)
    {G : SurfaceGroup} (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G)
local notation "Γ₀" => linearGroup G
local notation "μ₀" => OrbitSurface.area (linearGroup G)

theorem disk_area (i : Fin S.size) :
    (∫ z, S.cover.weight i i z * Real.exp (areaLog (K ∘ parametrization hr (S.disk i)) z)) =
      (∫ p, globalWeight hr C S K i p ∂μ₀) / 2 := by
  let e := measuredDisk hr C S K i
  rw [globalWeight_eq, integral_indicator (projected_open e).measurableSet]
  have he : ∀ z ∈ e.target, Immerses Γ₀ e.symm z := fun _ hz =>
    uniformized_disk hr K (S.disk i) hz.1
  have ht : ∀ z, S.cover.weight i i z ≠ 0 → z ∈ e.target := fun _ hz =>
    ⟨S.supported i (subset_tsupport _ hz),mem_univ _⟩
  exact chartMass_integral e he (S.weight_smooth i i).continuous ht

theorem total_disk_area (hf : μ₀ univ ≠ ⊤) :
    (∑ i, ∫ z, S.cover.weight i i z * Real.exp (areaLog (K ∘ parametrization hr (S.disk i)) z)) =
      (μ₀ univ).toReal / 2 := by
  simp_rw [disk_area hr C S K]
  rw [← Finset.sum_div, ← integral_finsetSum Finset.univ
    (fun i _ => globalWeight_integrable hr C S K hf i)]
  simp_rw [globalWeight_sum hr C S K]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
