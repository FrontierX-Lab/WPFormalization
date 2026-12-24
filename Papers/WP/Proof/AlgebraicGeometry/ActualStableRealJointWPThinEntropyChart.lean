import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickGlobal

/-! Entropy uniformly bounded near each chart point, including singular fibres. -/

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

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion

open StableMarkedFamilyOver Brody
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "P" => domains hr
local notation "Q" => source hr
local notation "I₀" => Index (families hr)
local notation "I₁" => Index (families (stable_succ hr))
local notation "U₀" => Model (WP.dimension g n)
local notation "U₁" => Model (WP.dimension g (n + 1))
local notation "F" => forget hr
variable (j : Index (families hr))
local notation "G" => StableMarkedFamilyOver.family ((domains hr).family j)
local notation "s₀" => (P j).coordinates.point
local notation "π₀" => (G).prestable.projection
local notation "O₁" => (source hr).Orbits

variable {x : Model (WP.dimension g n)}
local notation "Λ₀" => Special (G) (s₀ x)

def Estimate (C : StableMarkedCurveFamily k₀ g n) [Smooth C.prestable.projection] (c : ℝ) :=
  ∀ S : Forget.Fibre.System (forget hr) C,
    (∀ k, Integrable (entropy μ U C S k)) ∧
      (∑ k, ∫ z, entropy μ U C S k z) ≤ c

theorem entropy_chart (hμ : FlatAtSites hr (specialSites hr) μ)
    (hx : x ∈ (P j).coordinates.domain) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ (C : StableMarkedCurveFamily k₀ g n)
      [Smooth C.prestable.projection], (C ⟶ (P).curve j y) → Estimate μ U C c := by
  obtain ⟨K,m,hK,ho,h⟩ := cover_near μ j hμ hx
  obtain ⟨b,_,hb⟩ := regular_upper U μ K hK ho
  obtain ⟨B,hB,h₀⟩ := ratio_lower μ U
  refine ⟨bound g n m b B,?_⟩
  filter_upwards [h] with y hy C _ e S
  exact entropy_fin μ U C S K (hy C e) hb hB (fun D _ hz ho' => h₀ D hz ho')

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
