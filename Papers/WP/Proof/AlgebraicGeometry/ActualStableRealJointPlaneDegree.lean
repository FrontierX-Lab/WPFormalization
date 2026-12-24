import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneSimple

/-! Compute the exceptional degree on a finite disk presentation of the fibre. -/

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


open Pieces.Moving.FibreIntegral.Plane
variable {ι : Type} [Fintype ι] {C : Cover ι}
    (P : Parametrization C (realDiagram (arrows hr)))

local notation "q" => complexify (WP.dimension g (n + 1))
local notation "H" => Clutch.Contract.stableSystem hr


set_option maxHeartbeats 1650000 in
-- The section is the actual derivative of stabilization at the retained marking.
theorem plane_degree (t : Fin n) (i : ι)
    (hw : C.weight i i =ᶠ[𝓝 (0 : ℂ)] 1)
    (ha : AnalyticAt ℂ (q ∘ P.param i) 0)
    (hz : Projection.collides H (source hr) (P.index i) t (q (P.param i 0)))
    (hd : deriv ((forget hr).density (P.index i) t ∘ (q ∘ P.param i)) 0 ≠ 0)
    (hn : ∀ j z, z ∈ tsupport (C.weight j j) →
      Projection.collides H (source hr) (P.index j) t (q (P.param j z)) → j = i ∧ z = 0) :
    P.degree (E₀ t) = 1 := by
  classical
  have hp : q (P.param i 0) ∈ ((source hr) (P.index i)).coordinates.domain := P.lands i 0
  have h (j z) := section_zero hr t (P.index j) (P.param j z) (P.lands j z)
  have h' : AnalyticAt ℂ ((sectionAt hr t).coord (P.index i) ∘ P.param i) 0 :=
    by
      change AnalyticAt ℂ ((forget hr).density (P.index i) t ∘ (q ∘ P.param i)) 0
      exact AnalyticAt.comp (f := q ∘ P.param i) (x := (0 : ℂ))
        ((forget hr).analytic_density (P.index i) t _ hp) ha
  have he := P.simple_count (W₀ t) (sectionAt hr t) (E₀ t) ({i} : Finset ι)
    (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; exact hw)
    (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; exact h')
    (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; exact (h _ 0).mpr hz)
    (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; exact hd)
    (fun j z hj hs => ⟨Finset.mem_singleton.mpr (hn j z hj ((h j z).mp hs)).1,
      (hn j z hj ((h j z).mp hs)).2⟩)
  rw [Finset.card_singleton,Nat.cast_one] at he
  exact he

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
