import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDisintegrationRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionAE

/-! An oriented fibre disintegration on the actual source and target atlases. -/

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


theorem regular : Collision.FibrePatch.Regular (markedProjection hr).map :=
  (forget hr).rank_ae hr (atlas hr) (atlas hr₁) S₀

theorem hasSubdivision : ∃ D : Subdivision (WP.dimension g (n + 1))
    (finite hr).choose (finite_base hr).choose,
    Aligned (markedProjection hr).map U₀ V₀ D D₀ ∧ Oriented D :=
  (regular hr).disintegrate D₀ U₀ V₀

def division := (hasSubdivision hr).choose

theorem aligned : Aligned (markedProjection hr).map U₀ V₀ (division hr) D₀ :=
  (hasSubdivision hr).choose_spec.1

theorem oriented : Oriented (division hr) :=
  (hasSubdivision hr).choose_spec.2

theorem by_moments (L : logComparison hr)
    (b c : AtlasUnion.Connections S₀) (t : AtlasUnion.LogConnection R₀ (frames hr))
    (ξ : (realDiagram S₀).forms 3) (η : (realDiagram R₀).forms 1)
    (hs : ∀ i : Fin n, moments hr (division hr) (b i.succ) 1)
    (hd : moments hr (division hr) (b 0) (2 * (g : ℝ) - 2 + n))
    (hq : MatrixTest D₀ V₀ U₀ (division hr)
      ((realDiagram S₀).wedge (c 0).curvature (c 0).curvature + (realDiagram S₀).differential 3 ξ)
      (t.curvature + (realDiagram R₀).differential 1 η)) : GermForgetful g n :=
  from_integrals hr (division hr) L (aligned hr) (oriented hr) b c t ξ η hs hd hq

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
