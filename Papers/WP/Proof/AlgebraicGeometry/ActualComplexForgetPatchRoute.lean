import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchPlace

/-! The analytic route to the total space over the common chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Patch

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "G" => Arrow.branch (gate D R hx)

def liftable (y : Model e) : Prop :=
  (F D.i).point y ≫ L = (G).point (F.onChart D.i y) ≫ M

theorem passage {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ y in 𝓝 (D.a z), D.liftable R hx y ∧ F.onChart D.i y ∈ (G).change.source := by
  have h : F.onChart D.i (D.a z) ∈ (G).change.source := by
    rw [D.projects _ hz]
    exact (G).center
  filter_upwards [(Q D.i).coordinates.isOpen.eventually_mem (D.lands z),
    (F.analytic _ _ (D.lands z)).continuousAt.eventually
      ((G).change.open_source.eventually_mem h)] with y hy ht
  exact ⟨((F D.i).right _ hy).trans ((G).left _ ht).symm,ht⟩

open scoped Classical in
def route (y : Model e) : Point (pullback L M) :=
  if h : D.liftable R hx y then
    pullback.lift ((F D.i).point y) ((G).point (F.onChart D.i y)) h
  else
    pullback.lift ((F D.i).point (D.a 0)) ((G).point (F.onChart D.i (D.a 0)))
      (D.passage R hx (mem_closedBall_self D.disk.pos.le)).self_of_nhds.1

theorem route_spec {y : Model e} (hy : D.liftable R hx y) :
    D.route R hx y ≫ B = (F D.i).point y ∧
      D.route R hx y ≫ V = (G).point (F.onChart D.i y) := by
  rw [route,dite_eq_left hy]
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

theorem route_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    D.route R hx (D.a z) ≫ D.place R =
      D.disk.point z ≫ pullback.fst (P.family j).family.prestable.projection
        ((P j).coordinates.point x) := by
  obtain ⟨hl,hv⟩ := D.route_spec R hx (D.passage R hx hz).self_of_nhds.1
  apply D.place_at R hx hz hl
  rw [hv,D.projects _ hz]
  exact (G).at_center
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
