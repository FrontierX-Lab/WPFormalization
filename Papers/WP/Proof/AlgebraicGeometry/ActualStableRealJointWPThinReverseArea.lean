import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPatchFrame

/-! Coordinate invariance of the hyperbolic density under a locally invertible readout. -/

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
open scoped UpperHalfPlane MatrixGroups

theorem reverse_area {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {A B : ℂ → FilledPoint Γ} {z : ℂ} {f : ℂ → ℂ}
    (ha : Immerses Γ A z) (ho : A z ∈ range (oldPoint Γ))
    (hf : AnalyticAt ℂ f z) (hn : deriv f z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, B (f y) = A y) :
    areaLog B (f z) = areaLog A z - Real.log (Complex.normSq (deriv f z)) := by
  let u := HasStrictDerivAt.localInverse f (deriv f z) z hf.hasStrictDerivAt hn
  have hu : AnalyticAt ℂ u (f z) := hf.analyticAt_localInverse hn
  have hd : deriv u (f z) = (deriv f z)⁻¹ :=
    (hf.hasStrictDerivAt.to_localInverse hn).hasDerivAt.deriv
  have hu₀ : u (f z) = z := (hf.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hg : ∀ᶠ w in 𝓝 (f z), f (u w) = w := hf.hasStrictDerivAt.eventually_right_inverse hn
  have ht := hu.continuousAt.tendsto
  rw [hu₀] at ht
  have he' : ∀ᶠ y in 𝓝 (f z), B y = A (u y) := by
    filter_upwards [ht.eventually he,hg] with y hy hy'
    rwa [hy'] at hy
  have hm : Real.exp (areaLog B (f z)) =
      Real.exp (areaLog A (u (f z))) * Complex.normSq (deriv u (f z)) :=
    area_change (Diffeomorph.refl _ _ _) (fun p => ⟨p,rfl⟩) (fun p => ⟨p,rfl⟩)
      (by rwa [hu₀]) (by rwa [hu₀]) hu (by rw [hd]; exact inv_ne_zero hn) he'
  rw [hu₀,hd,map_inv₀,← div_eq_mul_inv] at hm
  apply Real.exp_injective
  rwa [Real.exp_sub,Real.exp_log (Complex.normSq_pos.mpr hn)]

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
