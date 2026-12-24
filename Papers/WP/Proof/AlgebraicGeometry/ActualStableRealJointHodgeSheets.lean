import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePartition

/-! The normalized orbit cutoffs carry actual Hodge transitions on every branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale ComplexEtale.Pieces

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

open Realization

variable (a : U.Sheets i z)

abbrev destination := (U.piece a.1).target

abbrev chart := germ z.property (U.piece a.1).inside a.2

theorem at_window : U.position i z a z.val ∈ (U.cover.piece a.1).support := by
  rw [show U.position i z a z.val = a.2.val.1 from (U.chart i z a).center]
  exact a.2.property.1

def framedTarget : Patch z.val where
  i := (U.destination i z a).1
  x := (U.window a.1).x
  param := fun t => (U.window a.1).param (U.position i z a t)
  regular := by
    have hr := (U.window a.1).regular _ (U.at_window i z a)
    have h : AnalyticAt ℂ (U.position i z a) z.val := (U.chart i z a).analytic
    filter_upwards [h.eventually_analyticAt, h.continuousAt.eventually
      (show RegularNear _ _ from hr)] with t ht he
    intro r
    exact (he r).comp ht

local notation "idx" => U.destination i z a

theorem framedTarget_projects :
    ∀ᶠ t in 𝓝 z.val, (U.framedTarget i z a).param t ≫
      (Chart.patch idx.1 (U.window a.1).x).inc = base idx (U.position i z a t) :=
  (U.chart i z a).analytic.continuousAt.eventually
    ((U.window a.1).projects _ (U.at_window i z a))

def span : Span (patch i z.property) (U.framedTarget i z a) (R₀ i idx).W :=
  MarkedChartSpan.composeRight (P idx).j
    (MarkedChartSpan.composeRight (P i).j (R₀ i idx).span.flip).flip

theorem realizes :
    let A := patch i z.property
    let B := U.framedTarget i z a
    let C := U.span i z a
    ∃ (g : Character.Arrow A B) (s : Model d → Point (restricted A B C)),
      AnalyticPoints s z.val ∧ ∀ᶠ v in 𝓝 z.val,
        s v ≫ forget A B C = (U.chart i z a).point v ∧ s v ≫ transport A B C = g.branch v := by
  let _ := (R₀ i idx).affine
  apply through (patch i z.property) (U.framedTarget i z a) (U.span i z a)
    (U.chart i z a).lift.analytic
  · filter_upwards [(U.chart i z a).lift.projects, patch_projects i z.property] with v hv hp
    change (U.chart i z a).point v ≫ (R₀ i idx).span.left ≫ (P i).j = _
    rw [← Category.assoc,hv]
    exact hp.symm
  · filter_upwards [(U.chart i z a).side, U.framedTarget_projects i z a] with v hv hp
    change (U.chart i z a).point v ≫ (R₀ i idx).span.right ≫ (P idx).j = _
    rw [← Category.assoc,hv.2.2]
    exact hp.symm

def arrow : Character.Arrow (patch i z.property) (U.framedTarget i z a) :=
  (U.realizes i z a).choose

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
