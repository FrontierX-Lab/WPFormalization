import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinReach

/-! Integration of the regular region and any bounded number of smoothing collars. -/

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
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

open Extension

variable (K : Set (source hr).Orbits) {b B : ℝ}

def bound (g n m : ℕ) (b B : ℝ) :=
  max b B * (((n : ℝ) - (2 - 2 * (g : ℝ))) * π) +
    Cylinder.cost B (Real.exp (b + Real.log 8)) * (m * (8 * π))

def Covered (m : ℕ) :=
  ∃ (ι : Type) (_ : Fintype ι) (E : ι → Band hr R), Fintype.card ι ≤ m ∧
    ∀ x : Surface hr R, (∀ i, x ≠ Surface.marked hr i) → site R x ∉ K →
      ∃ j, reaches μ R (E j) K x

theorem entropy_fin {m : ℕ} (h : Covered μ R K m)
    (hc : on_compact μ U K b) (hB : 0 ≤ B)
    (hl : ∀ (D : Patch (forget hr) R) {z : ℂ},
      z ∈ ball (0 : ℂ) D.disk.r → (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      -B ≤ fibreRatio μ D U z) :
    (∀ k, Integrable (entropy μ U R S k)) ∧
      (∑ k, ∫ z, entropy μ U R S k z) ≤ bound g n m b B := by
  obtain ⟨ι,_,E,hm,hh⟩ := h
  let F := fun k z => ∑ j, strip R S k (E j) z
  let c := Cylinder.cost B (Real.exp (b + Real.log 8))
  let G := fun k z => max b B * mass U R S k z + c * F k z
  have hc' : 0 ≤ c := Cylinder.cost_nonneg hB (Real.exp_pos _).le
  have hi k : Integrable (F k) := integrable_finsetSum _ fun j _ =>
    (strip_int R S k (E j)).1
  have hg k : Integrable (G k) :=
    ((mass_integrable U R S k).const_mul _).add ((hi k).const_mul _)
  have he k : ∀ᵐ z, entropy μ U R S k z ≤ G k z := by
    have h₀ : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (0 : ℂ))
    filter_upwards [h₀] with z hz
    by_cases hw : z ∈ tsupport (S.weight k k)
    · obtain ⟨ht,ho⟩ := cell_point R S k hw hz
      exact pointwise μ U R S k K E hc hB hh hw hz (hl _ ht ho)
    rw [entropy,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    exact add_nonneg (mul_nonneg (hB.trans (le_max_right _ _)) (mass_nonneg U R S k z))
      (mul_nonneg hc' (Finset.sum_nonneg fun j _ => strip_nonneg R S k (E j) z))
  have hf k : Integrable (entropy μ U R S k) := by
    apply (hg k).mono' (entropy_measurable μ U R S k).aestronglyMeasurable
    filter_upwards [he k] with z hz
    rwa [Real.norm_of_nonneg (entropy_nonneg μ U R S k z)]
  refine ⟨hf,(Finset.sum_le_sum fun k _ => integral_mono_ae (hf k) (hg k) (he k)).trans ?_⟩
  unfold G bound
  simp_rw [integral_add ((mass_integrable U R S _).const_mul (max b B))
    ((hi _).const_mul c),integral_const_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    mass_sum U R S]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc')
  unfold F
  simp_rw [integral_finsetSum _ (fun j _ => (strip_int R S _ (E j)).1)]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => strip_sum R S (E j)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
