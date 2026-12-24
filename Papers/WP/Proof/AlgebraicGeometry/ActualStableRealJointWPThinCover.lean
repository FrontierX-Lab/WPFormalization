import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinComparison

/-! Uniform collar coverage on all smooth fibres over one lower parameter neighborhood. -/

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

theorem cover_near (hμ : FlatAtSites hr (specialSites hr) μ)
    (hx : x ∈ (P j).coordinates.domain) :
    ∃ (K : Set (O₁)) (m : ℕ), IsCompact K ∧ Disjoint K (specialSites hr) ∧
      ∀ᶠ y in 𝓝 x, ∀ (C : StableMarkedCurveFamily k₀ g n) [Smooth C.prestable.projection],
        (C ⟶ (P).curve j y) → Covered μ C K m := by
  classical
  let _ := ((P).family j).noetherian
  let _ := finite_special (G) (s₀ x)
  let _ : Fintype (Λ₀) := Fintype.ofFinite _
  let A := fun u : Λ₀ => (special_model (G) (s₀ x) u).some
  have he (u : Λ₀) :
      ∃ V, Window (A u) V ∧ Excludes A u V ∧ ∀ᶠ b in 𝓝 x, ∀ w ∈ V, ∀ v,
        Footprint j v b (w ≫ (A u).j) → v ∉ activeCurvature hr μ := by
    obtain ⟨W,hW,hW'⟩ := flat_near μ j hμ hx u (A u)
    obtain ⟨V,hV,h₁,h₂⟩ := separate_window A u hW
    exact ⟨V,hV,h₂,hW'.mono fun _ h w hw => h w (h₁ hw)⟩
  choose V D hE hV using he
  have hf (u : Λ₀) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, Filled (A u) (V u) d (s₀ y) := by
    obtain ⟨d,hd,hd'⟩ := filled (A u) (V u) (D u)
    have h₀ : (A u).m ≫ (A u).j ≫ π₀ = s₀ x := by
      rw [← Category.assoc,(A u).center,u.property.1]
    rw [h₀] at hd'
    have h : PointLimit (s₀) (𝓝 x) (s₀ x) :=
      fun r => (((P j).coordinates.analytic x hx).self_of_nhds r).continuousAt
    exact ⟨d,hd,(tendsto_around.mpr h).eventually hd'⟩
  choose r hd hf' using hf
  obtain ⟨K,hK,hK',hc⟩ := core j hx A V r D hE hd
  refine ⟨K,Fintype.card ((Λ₀) × Bool),hK,hK',?_⟩
  filter_upwards [hc,eventually_all.mpr hV,eventually_all.mpr hf'] with y hy hy' hy'' C _ e
  apply covered_bands μ (comparison j e) A V r D hd hy''
  · intro u a w hw he'
    have h₀ := site_footprint j e a
    rw [← he'] at h₀
    refine ⟨hy' u w hw _ h₀,?_⟩
    intro ht
    by_contra hn
    exact (hy _ hn _ h₀).2 u w hw rfl ht
  intro a ha
  exact (hy _ ha _ (site_footprint j e a)).1

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
