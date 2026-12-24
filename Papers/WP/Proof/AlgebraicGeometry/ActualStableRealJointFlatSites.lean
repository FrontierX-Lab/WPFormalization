import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFromNodes

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlattenFinite

/-! Flatten the actual source metric above a finite closed relative locus. -/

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

variable (K : Set (source hr).Orbits)

def Sparse : Prop :=
  IsClosed K ∧ ∀ v, (K ∩ (forget hr).orbitMap R₀ S₀ ⁻¹' {v}).Finite

def FlatAtSites (μ : SourceMetric hr) : Prop :=
  ∀ i y (hy : y ∈ (source hr i).coordinates.domain),
    (source hr).orbit ⟨i, y, hy⟩ ∈ K → ∀ᶠ w in 𝓝 y, (forget hr).FibreFlat μ i w

theorem exists_flat (hk : Sparse hr K) : ∃ μ, FlatAtSites hr K μ := by
  let _ := actual_compact hr
  let _ := compact hr
  exact (forget hr).flatten_finite R₀ (freshMetric hr) hk.1 hk.2

def FlatTest : Prop :=
  0 < WP.dimension g n → ∃ K, Sparse hr K ∧
    ∀ (μ : SourceMetric hr), FlatAtSites hr K μ →
      ∀ (V : NormalWindows (frames hr)) (hV : AdaptedWindows V), AcrossNodes hr μ hV

theorem local_of_flat (h : FlatTest hr) : LocalTest hr := by
  intro hd
  obtain ⟨K,hK,ht⟩ := h hd
  obtain ⟨μ,hm⟩ := exists_flat hr K hK
  obtain ⟨V,hV⟩ := adapted_windows (frames hr) hr
  exact ⟨μ,V,hV,ht μ hm V hV⟩

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
