import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDetect

/-! Locate the transverse parameter at a node actually contracted to the retained mark. -/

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

attribute [local instance] finiteType PointedPrestableFamily.lfp

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "Q" => source hr
local notation "D₀" => Projection.model (stableSystem hr) (source hr) i
local notation "G" => StableMarkedFamilyOver.family (Pieces.family (source hr) i)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "j₁" => complexify (WP.dimension g (n + 1))

open Smoothing Physical.Poincare
local notation "V" => Model (WP.dimension g (n + 1))


theorem section_tail (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((j₁).symm x) = 0) :
    ∃ a : Nodes (G) ((Q i).coordinates.point x),
      let p := a.val ≫ SmoothingDensity.inc (G)
      p ≫ (D₀).c = (Q i).coordinates.point x ≫ (D₀).old.prestable.marks t ∧
      ∃ M : Sheet.ModelAt (G) p, ∃ u : V → ℂ, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
        ∀ᶠ y in 𝓝 x, (sectionAt hr t).coord i ((j₁).symm y) =
          M.pair.parameter ((Q i).coordinates.point y) * u y := by
  let Y := joined (stable_succ hr) i
  let A := (Q i).coordinates
  let _ : IsAffine (Y none).base := (Q i).affine
  let _ := (Q i).immersion
  let _ : Smooth (families (stable_succ hr) i.1).ground :=
    SmoothOfRelativeDimension.smooth (WP.dimension g (n + 1)) _
  let _ : LocallyOfFiniteType (Y none).ground :=
    inferInstanceAs (LocallyOfFiniteType ((Q i).j ≫ (families (stable_succ hr) i.1).ground))
  have he (y : V) : (sectionAt hr t).coord i ((j₁).symm y) = (forget hr).density i t y :=
    congrArg ((forget hr).density i t) ((j₁).apply_symm_apply y)
  rw [he] at hz
  obtain ⟨w,hw,hc⟩ := (forget hr).vertical_contract hr (atlas hr) (atlas (stable_succ hr))
    i hx t hz
  obtain ⟨a,ha,M,u,hu,hu',h⟩ := detects_divisor Y none A hx
    (joined_atlas (stable_succ hr) i Jet.base)
    ((forget hr).analytic_density i t x hx) hz hw
    ((A.isOpen.eventually_mem hx).mono fun _ hy => section_smooth_ne hr i hy t)
  refine ⟨a,hc _ ((Category.assoc _ _ _).trans a.property) ha,M,u,hu,hu',?_⟩
  filter_upwards [h] with y hy
  rw [he]
  exact hy

theorem section_iff_node (hx : x ∈ (Q i).coordinates.domain) (t : Fin n) :
    (sectionAt hr t).coord i ((j₁).symm x) = 0 ↔
      ∃ p : Point (G).prestable.curve, p o ∉ (G).prestable.projection.smoothLocus ∧
        p ≫ (D₀).c = (Q i).coordinates.point x ≫ (D₀).old.prestable.marks t := by
  refine ⟨fun h => ?_,fun ⟨p,hp,he⟩ => node_section hr i hx t p hp he⟩
  obtain ⟨a,he,-⟩ := section_tail hr i hx t h
  refine ⟨a.val ≫ SmoothingDensity.inc (G),?_,he⟩
  have hm : (a.val ≫ SmoothingDensity.inc (G)) o ∈ Set.range (SmoothingDensity.inc (G)) :=
    ⟨_,rfl⟩
  rw [SmoothingDensity.inc_range] at hm
  exact hm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
