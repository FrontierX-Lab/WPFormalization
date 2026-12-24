import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLanding

/-! Finite counting with the source partition of unity at every smooth fibre point. -/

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


variable (k : Index (families (stable_succ hr))) (z : Model (WP.dimension g (n + 1)))
variable (b : (source hr).curve k z ⟶ B.source)

def asSheet (a : Landings hr i j x B) (c : (source hr).curve k z ⟶ B.source) :
    (source hr).Sheets k I₀ z (Src).support := ⟨a.1, c ≫ a.2⟩

def landedEquiv (c : (source hr).curve k z ⟶ B.source) :
    Landings hr i j x B ≃ (source hr).Sheets k I₀ z (Src).support where
  toFun a := asSheet hr i j x B k z a c
  invFun a := ⟨a.1, Groupoid.inv c ≫ a.2⟩
  left_inv a := by
    obtain ⟨y,a⟩ := a
    simp [asSheet]
  right_inv a := by
    obtain ⟨y,a⟩ := a
    simp [asSheet]

include b in
theorem landed_mass (hz : z ∈ ((source hr) k).coordinates.domain) :
    (∑ᶠ a, landedWeight hr i j x B a) = Pieces.mass S₀ Src k z := by
  rw [mass_sheets S₀ Src hz]
  exact finsum_eq_of_bijective _ (landedEquiv hr i j x B k z b).bijective (fun _ => rfl)

include b in
theorem finite_arrivals (hz : z ∈ ((source hr) k).coordinates.domain) :
    Finite (Arrivals hr i j x B) := by
  let _ := fibre_finite S₀ hz (Src).compact (Src).inside
  exact Finite.of_injective _
    (((sheetEquiv S₀ hz (Src).inside).injective.comp
      (landedEquiv hr i j x B k z b).injective).comp (landing_injective hr i j x B))
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
