import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOrbitWindow

/-! A compact subset away from all old marks and nodes containing the vertical curvature. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr

local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "D" => subdivision D₀ U₀ V₀ (regular hr)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative AtlasUnion WP.External.TopPairing
open Moving.FibreIntegral.Relative.Density Forget.Fibre.System

namespace Extension

local notation "d" => WP.dimension g n
local notation "I" => Index (families hr)

variable {i : Index (families hr)} {x : Model (WP.dimension g n)}


open Set
local notation "F" => forget hr
local notation "Q" => source hr

def specialSites := (F).nodeLocus ∪ ⋃ t, (F).retainedSite t

theorem sparse_special : Sparse hr (specialSites hr) := by
  refine ⟨(F).closed_nodeLocus.union
    (isClosed_iUnion_of_finite (F).closed_retainedSite),fun v => ?_⟩
  rw [specialSites,union_inter_distrib_right,iUnion_inter]
  exact ((sparse_nodes hr).2 v).union (Set.finite_iUnion fun t =>
    ((F).unique_retainedSite R₀ S₀ t v).finite)

def activeCurvature (μ : SourceMetric hr) : Set (Q).Orbits :=
  closure {v | ∃ i y, ∃ hy : y ∈ (Q i).coordinates.domain,
    (Q).orbit ⟨i,y,hy⟩ = v ∧ ¬ (F).FibreFlat μ i y}

theorem active_compact (μ : SourceMetric hr) : IsCompact (activeCurvature hr μ) := by
  let _ := compact hr
  unfold activeCurvature
  exact isClosed_closure.isCompact

theorem active_regular {μ : SourceMetric hr} (hμ : FlatAtSites hr (specialSites hr) μ)
    (j : Index (families hr₁)) {y : Model (WP.dimension g (n + 1))}
    (hy : y ∈ (Q j).coordinates.domain)
    (h : (Q).orbit ⟨j, y, hy⟩ ∈ activeCurvature hr μ) :
    (F).regularPoint j y hy ∧ ∀ t, (F).density j t y ≠ 0 := by
  have hn : (Q).orbit ⟨j, y, hy⟩ ∉ specialSites hr := by
    intro hs
    have hw := Projection.orbit_window j S₀ hy (U := {w | (F).FibreFlat μ j w})
      (hμ j y hy hs)
    obtain ⟨v,hv,i,x,hx,he,hf⟩ := mem_closure_iff_nhds.mp h _ hw
    obtain ⟨w,hh,hw',he'⟩ := hv
    obtain ⟨a⟩ := ((Q).orbit_eq ⟨i,x,hx⟩ ⟨j,w,hw'⟩).mp (he.trans he'.symm)
    exact hf ((F).flat_transfer i R₀ μ hx hw' a hh)
  refine ⟨not_not.mp fun h' => hn (Or.inl (((F).mem_nodeLocus j hy).mpr h')),fun t h' => ?_⟩
  exact hn (Or.inr (mem_iUnion.mpr
    ⟨t,((F).mem_retainedSite t j hy).mpr (((F).zero_iff hr j t hy).mp h')⟩))

theorem thick_metric : ∃ μ, FlatAtSites hr (specialSites hr) μ :=
  exists_flat hr _ (sparse_special hr)

theorem flat_nodes {μ : SourceMetric hr} (hμ : FlatAtSites hr (specialSites hr) μ) :
    FlatAtSites hr (F).nodeLocus μ := fun j y hy h => hμ j y hy (Or.inl h)
end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
