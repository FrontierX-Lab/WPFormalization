import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRingBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll

/-! Integrability of each ordinary disk area by the measured orbit formula. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
local notation "h₁" => stable_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups ENNReal

open WP.Geometry.HyperbolicModel

theorem chart_integrable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : OpenPartialHomeomorph (FilledPoint Γ) ℂ) (he : ∀ z ∈ e.target, Immerses Γ e.symm z)
    {w : ℂ → ℝ} (hw : Continuous w) (ht : ∀ z, w z ≠ 0 → z ∈ e.target)
    (hi : IntegrableOn (w ∘ projectedChart e) (projectedSet e) (OrbitSurface.area Γ)) :
    Integrable (fun z => w z * Real.exp (areaLog e.symm z)) := by
  have hm := (projected_continuous e).aemeasurable
    (μ := OrbitSurface.area Γ) (projected_open e).measurableSet
  have hd : ∀ᵐ z ∂(volume.restrict e.target), Surface.chartDensity e z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hc : Integrable w (chartMass e) := (integrable_map_measure hw.aestronglyMeasurable hm).mpr hi
  rw [chartMass_density e he,
    integrable_withDensity_iff_integrable_smul₀' (Surface.chartDensity_measurable e he) hd] at hc
  have hv (z : ℂ) :
      (Surface.chartDensity e z).toReal • w z = 2 * (w z * Real.exp (areaLog e.symm z)) := by
    rw [Surface.chartDensity, ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    ring
  simp only [hv] at hc
  have hu : Function.support (fun z => w z * Real.exp (areaLog e.symm z)) ⊆ e.target :=
    fun z hz => ht z (left_ne_zero_of_mul hz)
  exact (integrableOn_iff_integrable_of_support_subset hu).mp
    ((integrable_const_mul_iff (by norm_num : IsUnit (2 : ℝ)) _).mp hc)

def mass (z : ℂ) := Wₖ z * Real.exp (hyperbolicLog hr U (Dₖ) z)

theorem mass_integrable : Integrable (mass U R S k) := by
  let J := develop hr U R
  let e := measuredDisk hr R S J k
  have h := globalWeight_integrable hr R S J (finite_area (U R).choose) k
  rw [globalWeight_eq,integrable_indicator_iff (projected_open e).measurableSet] at h
  have he : ∀ z ∈ e.target, Immerses _ e.symm z := fun _ hz =>
    uniformized_disk hr J (S.disk k) hz.1
  have ht : ∀ z, S.cover.weight k k z ≠ 0 → z ∈ e.target := fun _ hz =>
    ⟨S.supported k (subset_tsupport _ hz),mem_univ _⟩
  exact chart_integrable e he (S.weight_smooth k k).continuous ht h

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
