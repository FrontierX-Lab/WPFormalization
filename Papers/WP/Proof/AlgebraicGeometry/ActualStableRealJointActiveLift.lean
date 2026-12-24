import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSheetCount

/-! Identify vertical parameters with source points marked by an isomorphism to the target. -/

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





local notation "q" => complexify (WP.dimension g (n + 1))
local notation "H" => Clutch.Contract.stableSystem hr


variable (i : Fin (finite hr).choose) (j : Fin (finite_base hr).choose)
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable (x : RealModel (WP.dimension g n))

abbrev Active := {t : (A).Item × RealModel 1 // t.2 ∈ (A).active x t.1}

abbrev MarkedLift := Σ y : {y : RealModel (WP.dimension g (n + 1)) // (Src).realWeight y ≠ 0},
  ((domains hr).curve ((F₀).onIndex (Src).target)
    (complexify _ ((F₀).onChart (Src).target y.val)) ⟶
      (domains hr).curve (Dst).target (complexify _ x))

def label (t : Active hr i j x) : MarkedLift hr i j x :=
  ⟨⟨(A).slice x t.val.1 t.val.2,(A).positive_source t.property⟩,
    ((A).unique_iso t.property).choose⟩

theorem label_spec (hx : (Dst).realWeight x ≠ 0) (t : Active hr i j x) :
    (A).realizes hx (label hr i j x t).1.property (label hr i j x t).2 t.val :=
  ((A).unique_iso t.property).choose_spec.1

theorem label_eq (hx : (Dst).realWeight x ≠ 0)
    (t : Active hr i j x) (a : MarkedLift hr i j x)
    (ha : (A).realizes hx a.1.property a.2 t.val) : label hr i j x t = a := by
  obtain ⟨⟨y,hy⟩,b⟩ := a
  have he : (A).slice x t.val.1 t.val.2 = y := ha.2.1
  subst y
  have hb := ((A).unique_iso t.property).choose_spec.2 b ha
  subst b
  rfl

theorem label_bijective (hx : (Dst).realWeight x ≠ 0)
    (h : Smooth ((domains hr).curve (Dst).target (complexify _ x)).prestable.projection) :
    Function.Bijective (label hr i j x) := by
  constructor
  · intro s t he
    have hs := label_spec hr i j x hx s
    rw [he] at hs
    exact Subtype.ext ((sheet_count hr i j x _ hx _ h _).unique hs (label_spec hr i j x hx t))
  intro a
  obtain ⟨t,ht,_⟩ := sheet_count hr i j x _ hx a.1.property h a.2
  exact ⟨⟨t,ht.1⟩,label_eq hr i j x hx _ a ht⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
