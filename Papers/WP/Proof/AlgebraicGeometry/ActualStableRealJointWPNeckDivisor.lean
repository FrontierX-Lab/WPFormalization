import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFactor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAdapted

/-! Local factorization of a retained cotangent section into one node and a holomorphic unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale Forget Forget.Fibre Pieces Clutch.Contract
open Collision (stable_succ)
open WP.Geometry.Prestable

attribute [local instance] finiteType

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "Q" => source hr
local notation "D₀" => Projection.model (stableSystem hr) (source hr) i
local notation "G" => StableMarkedFamilyOver.family (Pieces.family (source hr) i)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "j₁" => complexify (WP.dimension g (n + 1))

open Smoothing Physical.Poincare
local notation "V" => Model (WP.dimension g (n + 1))

theorem section_factor (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((j₁).symm x) = 0) :
    let I₀ := Nodes (G) ((Q i).coordinates.point x)
    ∃ M : ∀ a : I₀, Sheet.ModelAt (G) (a.val ≫ SmoothingDensity.inc (G)),
      ∃! a : I₀, ∃ u : V → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
        ∀ᶠ y in 𝓝 x, (sectionAt hr t).coord i ((j₁).symm y) =
          (M a).pair.parameter ((Q i).coordinates.point y) * u y := by
  let Y := joined (stable_succ hr) i
  let A := (Q i).coordinates
  let d := WP.dimension g (n + 1)
  let _ : IsAffine (Y none).base := (Q i).affine
  let _ := (Q i).immersion
  let _ : Smooth (families (stable_succ hr) i.1).ground :=
    SmoothOfRelativeDimension.smooth d _
  let _ : LocallyOfFiniteType (Y none).ground :=
    inferInstanceAs (LocallyOfFiniteType ((Q i).j ≫ (families (stable_succ hr) i.1).ground))
  obtain ⟨e,c,M,h,hc,ha,hi,h'⟩ := modeled_chart Y none A hx
    (joined_atlas (stable_succ hr) i Jet.base)
  let f := (forget hr).density i t
  have he (y : V) : (sectionAt hr t).coord i ((j₁).symm y) = f y := by
    change f ((j₁) ((j₁).symm y)) = f y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [he] at hz
  obtain ⟨v,hv⟩ := (forget hr).density_simple hr (atlas hr) (atlas (stable_succ hr)) i hx t hz
  have hn : ∀ᶠ z in 𝓝 (0 : V), f (c.symm z) = 0 → ∃ l, z (e l) = 0 := by
    filter_upwards [h'] with z hz' h₀
    by_contra! h₁
    exact section_smooth_ne hr i hz'.2.1 t (hz'.2.2.1.mpr h₁) h₀
  have hfac := axis_factor e c h hc ha hi ((forget hr).analytic_density i t x hx) hz hv hn
  have tc : Tendsto c (𝓝 x) (𝓝 0) := hc ▸ ha.continuousAt.tendsto
  have hm : ∀ᶠ y in 𝓝 x, ∀ l, (M l).pair.parameter (A.point y) = c y (e l) := by
    filter_upwards [tc.eventually h',c.open_source.eventually_mem h] with y hy hy'
    intro l
    simpa only [c.left_inv hy'] using hy.2.2.2 l
  obtain ⟨a,⟨u,hu,hn',hu'⟩,hu₀⟩ := hfac
  refine ⟨M,a,⟨u,hu,hn',?_⟩,?_⟩
  · filter_upwards [hm,hu'] with y hy hy'
    rw [he,hy]
    exact hy'
  rintro b ⟨w,hw,hw',hw₀⟩
  apply hu₀
  refine ⟨w,hw,hw',?_⟩
  filter_upwards [hm,hw₀] with y hy hy'
  rw [he,hy] at hy'
  exact hy'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
