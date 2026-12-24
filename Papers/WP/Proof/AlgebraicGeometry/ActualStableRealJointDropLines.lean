import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDrop
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDegreeTest
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSquareTest

/-! The actual auxiliary atlas with the fixed marked sections and determinant frames. -/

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

def markedProjection : MarkedMap S₀ R₀ :=
  Projection.markedMap hr (forget hr) R₀ S₀

def sourceConnections : AtlasUnion.Connections S₀ :=
  fun i => (cover hr).cutoffs.connection S₀ i

def sourceLog : AtlasUnion.LogConnection S₀ (logFrames hr) :=
  (cover hr).cutoffs.detConnection S₀ (logFrames hr)

def sectionAt (i : Fin n) :
    OpenLineSection (Descent.exception (markedProjection hr) i) :=
  Projection.derivative (forget hr) R₀ S₀ i

def zeroFrames : Type :=
  (∀ i, SectionAlongZeros (sectionAt hr i) (markedLine S₀ i.succ)) ×
    ∀ i, SectionAlongZeros (sectionAt hr i) (markedLine S₀ 0)

def divisors (H : zeroFrames hr) : Divisors (markedProjection hr) :=
  Projection.divisors hr (forget hr) R₀ S₀ H.1 H.2

theorem criterion
    (Z : zeroFrames hr) (L : LogIso (markedProjection hr) (frames hr) (logFrames hr))
    (hs : ∀ i, HasDegree (markedProjection hr) U₀ V₀
      (exceptionConnection (connections hr) (sourceConnections hr) (markedProjection hr) i) 1)
    (hd : HasDegree (markedProjection hr) U₀ V₀ (sourceConnections hr 0)
      (2 * (g : ℝ) - 2 + n))
    (hq : SquareTest (markedProjection hr) U₀ V₀ (sourceConnections hr)
      (logarithmicConnection hr)) : GermForgetful g n :=
  ⟨_,_,families hr,families hr₁,finiteType hr,finiteType hr₁,domains hr,source hr,
    R₀,S₀,markedProjection hr,_,_,U₀,V₀,connections hr,sourceConnections hr,divisors hr Z,
    frames hr,logFrames hr,logarithmicConnection hr,sourceLog hr,L,
    atlas hr,atlas hr₁,hs,hd,hq⟩

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
