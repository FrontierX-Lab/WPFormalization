import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSheetFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeReparam

/-! Actual Hodge frame change at an arbitrary point of a source-chart transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace FramedCover

open Realization

variable (e : Pieces.Arrow (R₀)) {z : Model d} (hz : z ∈ e.branch.change.source)
include hz

abbrev source : (P e.i).coordinates.domain := ⟨z,e.branch.source hz⟩
abbrev target : (P e.j).coordinates.domain :=
  ⟨e.branch.change z,e.branch.target (e.branch.change.map_source hz)⟩

abbrev change_analytic : AnalyticAt ℂ e.branch.change z := e.branch.analytic z hz

abbrev A := patch e.i (source e hz).property
abbrev B := (patch e.j (target e hz).property).pull (φ := e.branch.change) (u := z)
  (change_analytic e hz)

abbrev sourceFrame := Frame.atSource e.i (source e hz)
abbrev targetFrame := Frame.atSource e.j (target e hz)

private theorem has_iso :
    ∃ f : (P).curve e.i z ⟶ (P).curve e.j (e.branch.change z),
      ((P).comparisonOfIso (source e hz).property (target e hz).property f).Factors
        (R₀ e.i e.j).span (e.branch.point z) :=
  Pieces.exists_iso_of_point _ _ (e.branch.left z hz) (e.branch.right z hz)

def iso : (P).curve e.i z ⟶ (P).curve e.j (e.branch.change z) :=
  (has_iso e hz).choose

theorem has_change :
    ∃ f : Arrow (A e hz) (B e hz),
      f.branch z = (sourceFrame e hz).point (targetFrame e hz) (iso e hz) := by
  let _ := (R₀ e.i e.j).affine
  let C := Frame.ambient e.i e.j
  have hl : ∀ᶠ t in 𝓝 z, e.branch.point t ≫ C.left =
      (A e hz).param t ≫ (Chart.patch e.i.1 (A e hz).x).inc := by
    filter_upwards [e.branch.change.open_source.mem_nhds hz,
      patch_projects e.i (source e hz).property] with t ht ht'
    change e.branch.point t ≫ (R₀ e.i e.j).span.left ≫ (P e.i).j = _
    rw [← Category.assoc,e.branch.left _ ht]
    exact ht'.symm
  have hr : ∀ᶠ t in 𝓝 z, e.branch.point t ≫ C.right =
      (B e hz).param t ≫ (Chart.patch e.j.1 (B e hz).x).inc := by
    filter_upwards [e.branch.change.open_source.mem_nhds hz,
      (change_analytic e hz).continuousAt.eventually
        (patch_projects e.j (target e hz).property)] with t ht ht'
    change e.branch.point t ≫ (R₀ e.i e.j).span.right ≫ (P e.j).j = _
    rw [← Category.assoc,e.branch.right _ ht]
    exact ht'.symm
  obtain ⟨f,t,_,he⟩ := through (A e hz) (B e hz) C
    (w := e.branch.point) (e.branch.regular z hz) hl hr
  obtain ⟨h₁,h₂⟩ := he.self_of_nhds
  exact ⟨f,Frame.detected_point (sourceFrame e hz) (targetFrame e hz) (iso e hz)
    (z := t z) (w := e.branch.point z) (t := transport (A e hz) (B e hz) C)
    (v := f.branch z) (has_iso e hz).choose_spec h₁ (factors (A e hz) (B e hz) C)
    h₂ f.lift.projects.self_of_nhds f.target.self_of_nhds⟩

def change : Arrow (A e hz) (B e hz) := (has_change e hz).choose

theorem change_point :
    (change e hz).branch z = (sourceFrame e hz).point (targetFrame e hz) (iso e hz) :=
  (has_change e hz).choose_spec

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
