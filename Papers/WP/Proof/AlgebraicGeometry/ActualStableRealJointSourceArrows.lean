import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointBased
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreIdentify

/-! The source arrows over a fixed point of a smooth fibre are counted separately. -/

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


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

abbrev targetCurve := B₀

variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
variable [Smooth (targetCurve hr j x).prestable.projection]

abbrev Hits := {t : Based hr i j x // B.point = (lift hr i j x t).point}

abbrev Arrivals := Σ y : Weighted hr i, B.source ⟶ (source hr).curve I₀ (q y.val)

def arrival (t : Hits hr i j x B) : Arrivals hr i j x B :=
  ⟨t.val.1, (B.unique (lift hr i j x t.val) t.property).choose⟩

theorem arrival_spec (t : Hits hr i j x B) :
    (arrival hr i j x B t).2.iso.hom ≫ (lift hr i j x t.val).contract = B.contract :=
  (B.unique (lift hr i j x t.val) t.property).choose_spec.1

theorem arrival_bijective : Function.Bijective (arrival hr i j x B) := by
  constructor
  · rintro ⟨⟨y,u⟩,hu⟩ ⟨⟨z,v⟩,hv⟩ he
    have h : y = z := congrArg Sigma.fst he
    subst z
    have ha := arrival_spec hr i j x B ⟨⟨y,u⟩,hu⟩
    have he' : (arrival hr i j x B ⟨⟨y,u⟩,hu⟩).2 = (arrival hr i j x B ⟨⟨y,v⟩,hv⟩).2 :=
      eq_of_heq (Sigma.mk.inj he).2
    rw [he'] at ha
    have hb := arrival_spec hr i j x B ⟨⟨y,v⟩,hv⟩
    have huv : u = v := (G₀).fixed_unique I₀ ((Src).inside ((Src).supportReal y.property))
      u v
      ((cancel_epi (arrival hr i j x B ⟨⟨y,v⟩,hv⟩).2.iso.hom).mp (ha.trans hb.symm))
    subst v
    rfl
  rintro ⟨y,a⟩
  obtain ⟨u,hu,_⟩ := (G₀).identify B I₀ ((Src).inside ((Src).supportReal y.property)) a
  let t : Based hr i j x := ⟨y,u⟩
  have he : B.point = (lift hr i j x t).point := B.point_eq (a := a) hu
  refine ⟨⟨t,he⟩,?_⟩
  have h := (B.unique (lift hr i j x t) he).choose_spec.2 a hu
  exact Sigma.ext rfl (heq_of_eq h.symm)
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
