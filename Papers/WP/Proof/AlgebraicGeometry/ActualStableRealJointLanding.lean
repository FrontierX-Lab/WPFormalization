import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLocated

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


variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))


abbrev Landings := Σ z : (Src).support, B.source ⟶ (source hr).curve I₀ z.val

def landing (a : Arrivals hr i j x B) : Landings hr i j x B :=
  ⟨⟨q a.1.val, (Src).supportReal a.1.property⟩, a.2⟩

theorem landing_injective : Function.Injective (landing hr i j x B) := by
  rintro ⟨y,a⟩ ⟨z,b⟩ he
  have hy : q y.val = q z.val := congrArg (fun k => k.1.val) he
  have hz : y = z := Subtype.ext ((q).injective hy)
  subst z
  exact Sigma.ext rfl (Sigma.mk.inj he).2

def landedWeight (a : Landings hr i j x B) := (Src).weight a.1.val

theorem landing_range :
    Set.range (landing hr i j x B) = Function.support (landedWeight hr i j x B) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact b.1.property
  obtain ⟨⟨z,hz⟩,a⟩ := a
  obtain ⟨y,rfl⟩ := (q).surjective z
  intro hy
  exact ⟨⟨⟨y,hy⟩,a⟩,rfl⟩

theorem landed_sum :
    (∑ᶠ a : Arrivals hr i j x B, (Src).realWeight a.1.val) =
      ∑ᶠ a, landedWeight hr i j x B a := by
  change (∑ᶠ a, landedWeight hr i j x B (landing hr i j x B a)) = _
  rw [← finsum_mem_range (landing_injective hr i j x B), landing_range,
    finsum_mem_support]
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
