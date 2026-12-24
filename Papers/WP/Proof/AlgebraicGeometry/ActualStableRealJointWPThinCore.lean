import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinDeep

/-! Uniform coverage of a neighborhood of all limiting special orbits. -/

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

theorem core (hx : x ∈ (P j).coordinates.domain) (A : ∀ z : Λ₀, ModelAt (G) z.val)
    (V : ∀ z, Set (Point (A z).W)) (r : Λ₀ → ℝ)
    (D : ∀ z, Window (A z) (V z)) (he : ∀ z, Excludes A z (V z))
    (hd : ∀ z, 0 < r z) :
    ∃ K : Set (O₁), IsCompact K ∧ Disjoint K (specialSites hr) ∧
      ∀ᶠ y in 𝓝 x, ∀ v, v ∉ K → ∀ w, Footprint j v y w → Deep A V r w := by
  let _ := compact hr
  let _ := finite_special (G) (s₀ x)
  let f := fun _ : Unit => Deep A V r
  have h : ∀ v ∈ specialSites hr, PositionOpen j (𝓝 ()) f v x := by
    intro v hv J l a _ z w hw h₀ hz
    have hh := h₀.mp hv
    unfold Bad at hh
    rw [hw] at hh
    let t : Λ₀ := ⟨w,hw,hh⟩
    obtain ⟨b,hb,hb'⟩ := hz.lift (A t).j (A t).center
    have ht := (tendsto_around.mpr hb).eventually (deep_near A V r D he hd t)
    filter_upwards [ht,hb'] with k hk hk'
    rw [hk'] at hk
    exact hk
  obtain ⟨U,hU,W,hW,B,hB,h₁⟩ :=
    position_compact j (𝓝 ()) f hx (sparse_special hr).1.isCompact h
  refine ⟨(interior B)ᶜ,isOpen_interior.isClosed_compl.isCompact,?_,?_⟩
  · exact Set.disjoint_left.mpr fun v hv hv' =>
      hv (mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet hv' hB))
  filter_upwards [hW] with y hy v hv w hw
  exact h₁ () (mem_of_mem_nhds hU) y hy v (interior_subset (not_not.mp hv)) w hw

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
