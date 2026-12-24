import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFlatSites

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodeLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodalOrbits

/-! A Hermitian metric flat along fibres in a neighbourhood of all actual nodes. -/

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

theorem sparse_nodes : Sparse hr (forget hr).nodeLocus := by
  refine ⟨(forget hr).closed_nodeLocus,?_⟩
  apply (forget hr).finite_nodes R₀ S₀
  exact fun i y hy h => ((forget hr).mem_nodeLocus i hy).mp h

theorem nodal_metric : ∃ μ, FlatAtSites hr (forget hr).nodeLocus μ :=
  exists_flat hr _ (sparse_nodes hr)

theorem of_node_metric
    (h : 0 < WP.dimension g n → ∀ μ, FlatAtSites hr (forget hr).nodeLocus μ →
      ∀ (V : NormalWindows (frames hr)) (hV : AdaptedWindows V), AcrossNodes hr μ hV) :
    GermForgetful g n :=
  from_nodes hr (local_of_flat hr (fun hd => ⟨_,sparse_nodes hr,h hd⟩))

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
