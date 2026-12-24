import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLandedMass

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


variable [Smooth (targetCurve hr j x).prestable.projection]

def sliceWeight (t : Located hr i j x B) :=
  (Src).realWeight ((A).slice x t.val.val.1 t.val.val.2)

theorem located_finite (hx : (Dst).realWeight x ≠ 0) : Finite (Located hr i j x B) := by
  obtain ⟨k,z,hz,⟨b⟩⟩ := (source hr).covers (atlas hr₁) B.source
  let _ := finite_arrivals hr i j x B k z b.symm hz
  exact Finite.of_injective _ (locatedArrow_bijective hr i j x B hx).1

theorem sliceWeight_mass (hx : (Dst).realWeight x ≠ 0) (k : Index (families hr₁))
    (z : Model (WP.dimension g (n + 1))) (hz : z ∈ ((source hr) k).coordinates.domain)
    (b : (source hr).curve k z ⟶ B.source) :
    (∑ᶠ t, sliceWeight hr i j x B t) = Pieces.mass S₀ Src k z := by
  rw [← landed_mass hr i j x B k z b hz,← landed_sum]
  exact finsum_eq_of_bijective _ (locatedArrow_bijective hr i j x B hx) (fun _ => rfl)

theorem located_unity (hx : (Dst).realWeight x ≠ 0) :
    ∑ l, ∑ᶠ t, sliceWeight hr l j x B t = 1 := by
  obtain ⟨k,z,hz,⟨b⟩⟩ := (source hr).covers (atlas hr₁) B.source
  exact (Finset.sum_congr rfl (fun l _ => sliceWeight_mass hr l j x B hx k z hz b.symm)).trans
    ((cover hr).partition S₀ hz)
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
